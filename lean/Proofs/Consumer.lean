import Proofs.Source
import Proofs.Compiler
import Statements.Lower

/-!
Interface between the generators and the simulation. The number of
available tests is fixed before the complementary capacity is chosen.
A supply may have other outputs, provided their debit suffices and
equality certifies both initial registers.
-/

namespace VASS

open Pool

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

def cleanup : Cost :=
  ((Cost.pure (popL 1).star).seq (Cost.pure (popR 1).star)).seq zeroL.star

theorem sim_cleanup (hr : 0 < r) : Sim V r (fun _ => cleanup) :=
  (((sim_popL (.const 1)).pure_star).seq
    ((sim_popR (.const 1)).pure_star)).seq (sim_zeroL hr).star

theorem cleanup_full (a : Pair) (n : ℕ) : cleanup a (0,0) n := by
  have hp : zeroL.star (0,0) (0,0) n := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact .tail ih ⟨rfl,rfl,rfl⟩
  refine ⟨(0,0),0,n,⟨(0,a.2),0,0,⟨?_,rfl⟩,⟨?_,rfl⟩,rfl⟩,hp,(Nat.zero_add _).symm⟩
  · rw [Action.star_iff]
    exact ⟨a.1,by simp [popL,tensor_rep,take_rep,keep_rep,Action.tensor,take,keep]⟩
  · rw [Action.star_iff]
    exact ⟨a.2,by simp [popR,tensor_rep,take_rep,keep_rep,Action.tensor,take,keep]⟩

def drain : Action Pool := keep ⊗ₐ keep ⊗ₐ (take 1).star ⊗ₐ keep

def nilPool : Pool := (0,0,0,0,0)

theorem drain_write : Writes V poolRead (fun _ => drain) :=
  idle.tensor (idle.tensor (take_one.star.tensor Writes.skip))

theorem drain_full (c : ℕ) : drain (0,0,c,0,0) nilPool := by
  refine ⟨rfl,rfl,?_,rfl⟩
  rw [Action.star_iff]
  exact ⟨c,by simp [take_rep,take,nilPool]⟩

theorem consume_sound {p : Action Pool} {T : Cost} (h : Meter r p (T.seq cleanup))
    {x : Pool} (e : p.seq drain x nilPool)
    (hd : bill r x.cap x.count ≤ x.debit)
    (hz : x.debit = bill r x.cap x.count → x.regs = (0,0)) :
    ∃ b n, T (0,0) b n := by
  obtain ⟨y,hp,hy⟩ := e
  have hyz : y.count = 0 := hy.1
  have hyd : y.debit = 0 := hy.2.1
  obtain ⟨n,_,hn,hb,he⟩ := h.sound hp
  rw [hyz,Nat.zero_add] at hn
  subst n
  rw [hyd,Nat.zero_add] at hb he
  obtain ⟨b,i,j,e,_,_⟩ := he (le_antisymm hb hd)
  rw [hz (le_antisymm hb hd)] at e
  exact ⟨b,i,e⟩

theorem consume_full {p : Action Pool} {T : Cost} (h : Meter r p (T.seq cleanup))
    {b : Pair} {n z : ℕ} (ht : T (0,0) b n) (hz : n ≤ z) :
    ∃ m, ∀ c, m ≤ c → p.seq drain (z,bill r c z,c,0,0) nilPool := by
  have e : T.seq cleanup (0,0) (0,0) z :=
    ⟨b,n,z-n,ht,cleanup_full _ _,by omega⟩
  obtain ⟨m,_,_,hm⟩ := h.full e
  refine ⟨m,fun c hc => ⟨(0,0,c,0,0),?_,drain_full _⟩⟩
  simpa only [pack,tot2,Nat.zero_add,Nat.sub_zero] using hm c 0 0 hc

/-- All obligations on an output relation for one fixed instance. -/
structure Supply (r t : ℕ) (E : Pool → Prop) : Prop where
  safe : ∀ ⦃x⦄, E x → bill r x.cap x.count ≤ x.debit ∧
    (x.debit = bill r x.cap x.count → x.regs = (0,0))
  exact : ∃ z, 2*t ≤ z ∧ ∀ m, ∃ c, m ≤ c ∧ E (z,bill r c z,c,0,0)

/-- Realize a generator and concatenate any printed consumer on the
same five logical counters, freezing all other physical counters. -/
def Supplies (k d : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ c : ℕ, ∃ E : Word → Pool → Prop,
    (∀ w, Supply r (F k (pad k c w.length)) (E w)) ∧
    ∀ T, Writes (inputs k) poolRead T →
      ∃ (i : Fin d) (p : Word → Program (Fin d)), Printable (inputs k) p ∧
        ∀ w, ReachesZero ((p w).graph i) ↔ ∃ y, E w y ∧ T w y nilPool

theorem Supplies.hard {k d : ℕ} (h : Supplies k d) : Hard k d := by
  rintro L ⟨m,q,c,M,dec⟩
  obtain ⟨r,hr,hg⟩ := h
  obtain ⟨E,he,hp⟩ := hg c
  obtain ⟨p,hp',hm⟩ := (M.sim_source (k := k) hr).seq (sim_cleanup hr)
  obtain ⟨i,u,hu,hu'⟩ := hp _ (hp'.seq drain_write)
  refine ⟨i,u,hu,fun w => ?_⟩
  rw [hu']
  obtain ⟨a,ha,hL⟩ := dec w
  rw [hL]
  constructor
  · rintro rfl
    obtain ⟨b,hb⟩ := M.source_full ha
    obtain ⟨z,hz,hc⟩ := (he w).exact
    obtain ⟨m,hm⟩ := consume_full (hm w) hb hz
    obtain ⟨c,hc,hout⟩ := hc m
    exact ⟨_,hout,hm c hc⟩
  · rintro ⟨s,hout,ht⟩
    obtain ⟨hd,hz⟩ := (he w).safe hout
    obtain ⟨b,n,hb⟩ := consume_sound (hm w) ht hd hz
    exact M.source_sound hb ha

end VASS
