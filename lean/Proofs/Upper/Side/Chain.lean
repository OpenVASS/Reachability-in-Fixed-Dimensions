import Proofs.Upper.Side.Guard

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d D S P R W T Q H K C r E p q : ℕ} {G w : List (Arc d)}
    {J U : Finset (Fin d)} {a b x : Row d} {u z : Stocking d}
    {k : Stage d} {s : List (Stage d)} {X : Type} {h : X → ℕ}

structure Traversed (G : List (Arc d)) (J : Finset (Fin d)) (S Q T D p q : ℕ)
    (x : Row d) (s : List (Stage d)) (w : List (Arc d)) : Prop where
  walk : Walk G p w q
  legal : Legal J x w
  length : w.length ≤ s.length*(T*S^142)
  error : ∀ i, (effect w i - (T : ℤ)*Stage.total s i).natAbs ≤ s.length*(Q*S^4)
  residue : ∀ i, (D : ℤ) ∣ effect w i - Stage.original s i

theorem Traversed.cons {v : List (Arc d)}
    (hw : k.part.Realized G S Q T D W k.request k.dir k.moves w) (hr : k.Records D)
    (hl : Legal J x w)
    (hv : Traversed G J S Q T D k.finish q (x+effect w) s v) :
    Traversed G J S Q T D k.start q x (k::s) (w++v) := by
  refine ⟨hw.walk.append hv.walk,hl.append hv.legal,?_,fun i => ?_,fun i => ?_⟩
  · rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm (s.length*_)]
    exact Nat.add_le_add hw.length hv.length
  · have h₁ := hw.error i
    have h₂ := hv.error i
    change _ ≤ (s.length+1)*(Q*S^4)
    rw [effect_append,show Stage.total (k::s) i = k.part.gain k.dir k.request k.moves i +
      Stage.total s i from rfl,mul_add,Nat.succ_mul]
    omega
  · obtain ⟨t,h₁,h₂,h₃⟩ := hw.residue
    have h₄ : (D : ℤ) ∣ effect w i - k.reference i := by
      simpa only [sub_add_sub_cancel] using dvd_add (h₃ i) (hr t h₁ h₂ i)
    rw [effect_append,show Stage.original (k::s) i = k.reference i + Stage.original s i from rfl,
      add_sub_add_comm]
    exact dvd_add h₄ (hv.residue i)

theorem Scanned.trace [Fintype X] (hs : Scanned G J h S Q T W C D p q U b a s)
    (hc : W ≤ C) (hd : D ≤ S) (hh : (∑ i, h i) ≤ S) (hx : Credit J U b a x T E)
    (he : E+s.length*(Q*S^4) ≤ T) : ∃ w, Traversed G J S Q T D p q x s w := by
  induction hs generalizing x E with
  | nil =>
    refine ⟨[],.nil _,?_,Nat.zero_le _,fun i => ?_,fun i => ?_⟩
    · intro u v e i hi
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
      simpa using hx.floor i hi
    · simp [Stage.total]
    · simp [Stage.original]
  | @cons k s q b a H hsel hr hmod ht hi hb hg _ ih =>
    obtain ⟨f,hf⟩ := peak_tickets _ _ _ _ _ _ _ _ _ hh hd ht
    obtain ⟨w,hw⟩ := hsel.2 k.request hr D k.moves f hf
    rw [List.length_cons,Nat.succ_mul] at he
    have hl := Stage.guard hg hc hw hx hb (by omega)
    have hx' := Stage.settle hg hc hw hx hb hi hsel (by omega)
    obtain ⟨v,hv⟩ := ih hx' (by omega)
    exact ⟨_,Traversed.cons hw hmod hl hv⟩

end VASS.Ordinary.Raw.Terminal
