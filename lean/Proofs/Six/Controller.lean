import Proofs.Ports

/-!
Prescribed zero cuts with one controlling counter. At an ordinary step we
charge the change in the current linear form. Reducing the coefficients at
a cut moves the value of the omitted terms into a nondecreasing surplus.
The weights can depend on the input and on the current unrolling index.
-/

namespace VASS.Six

open Action

abbrev SixSlots := ℕ × Pool
def sixRead := pairRead one poolRead

def wt (w a : Pool) : ℕ :=
  w.1*a.1 + w.2.1*a.2.1 + w.2.2.1*a.2.2.1 +
  w.2.2.2.1*a.2.2.2.1 + w.2.2.2.2*a.2.2.2.2

def coeff (w : Pool) : Ports → ℕ
  | .inl _ => w.1
  | .inr (.inl _) => w.2.1
  | .inr (.inr (.inl _)) => w.2.2.1
  | .inr (.inr (.inr (.inl _))) => w.2.2.2.1
  | .inr (.inr (.inr (.inr _))) => w.2.2.2.2

theorem credit {x y : Vec Ports} {i : Ports} (h : (UnitOp.inc i).Fires x y) (w : Pool) :
    wt w (poolRead y) = wt w (poolRead x) + coeff w i := by
  have H (j : Ports) : y j = x j + if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j; simpa using h.1
    · simp [hj,h.2 j hj]
  rcases i with (⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩) <;>
    simp [wt,poolRead,read4,read3,read2,pairRead,one,H,coeff,Nat.mul_add] <;> omega

variable {X : Type} {V : (X → ℕ) → Prop} {w u v : X → Pool} {R S : Action Pool}

def Small (V : (X → ℕ) → Prop) (w : X → Pool) :=
  ∀ i, Arithmetic V (fun x => coeff (w x) i)

def loaded (w : Pool) (e : ℕ) (s : Vec Ports) : ℕ × Vec Ports :=
  (wt w (poolRead s) + e,s)

theorem charge (hw : Small V w) (p : Program Ports) :
    ∃ T : X → Action (ℕ × Vec Ports), Writes V (pairRead one id) T ∧
      ∀ x e, Implements (loaded (w x) e) p.Run (T x) := by
  have act (a : UnitOp Ports) : Writes V id (fun _ => a.Fires) :=
    Writes.const (.act a) ⟨fun _ _ h => h,fun _ y h => ⟨y,h,rfl⟩⟩
  induction p with
  | empty => exact ⟨_,Writes.empty,fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h.elim⟩⟩
  | skip => exact ⟨_,Writes.skip,fun _ _ => .skip _⟩
  | act a =>
    cases a with
    | inc i =>
      refine ⟨_,(put_write (hw i)).tensor (act (.inc i)),fun x e => ⟨?_,?_⟩⟩
      · intro s t h
        refine ⟨?_,h⟩
        simp only [put,loaded,credit h]
        omega
      · rintro s ⟨n,t⟩ ⟨hn,h⟩
        refine ⟨t,h,Prod.ext ?_ rfl⟩
        change (UnitOp.inc i).Fires s t at h
        simp only [put,loaded,credit h] at *
        omega
    | dec i =>
      have inv {s t : Vec Ports} (h : (UnitOp.dec i).Fires s t) :
          (UnitOp.inc i).Fires t s := ⟨h.1,fun j hj => (h.2 j hj).symm⟩
      refine ⟨_,(take_write (hw i)).tensor (act (.dec i)),fun x e => ⟨?_,?_⟩⟩
      · intro s t h
        refine ⟨?_,h⟩
        simp only [take,loaded,credit (inv h)]
        omega
      · rintro s ⟨n,t⟩ ⟨hn,h⟩
        refine ⟨t,h,Prod.ext ?_ rfl⟩
        change (UnitOp.dec i).Fires s t at h
        simp only [take,loaded,credit (inv h)] at *
        omega
  | seq p q hp hq =>
    obtain ⟨P,hP,a⟩ := hp
    obtain ⟨Q,hQ,b⟩ := hq
    exact ⟨_,hP.seq hQ,fun x e => (a x e).seq (b x e)⟩
  | alt p q hp hq =>
    obtain ⟨P,hP,a⟩ := hp
    obtain ⟨Q,hQ,b⟩ := hq
    exact ⟨_,hP.alt hQ,fun x e => (a x e).alt (b x e)⟩
  | star p hp =>
    obtain ⟨P,hP,a⟩ := hp
    exact ⟨_,hP.star,fun x e => (a x e).star⟩

def Track (V : (X → ℕ) → Prop) (w u : X → Pool) (R : X → Action Pool) : Prop :=
  ∃ T : X → Action SixSlots, Writes V sixRead T ∧
    (∀ x e a y, T x (wt (w x) a + e,a) y →
      ∃ e', y.1 = wt (u x) y.2 + e' ∧ e ≤ e' ∧ (e' = e → R x a y.2)) ∧
    ∀ x e a b, R x a b → T x (wt (w x) a + e,a) (wt (u x) b + e,b)

theorem Track.seq {R S : X → Action Pool} (h : Track V w u R) (g : Track V u v S) :
    Track V w v (fun x => (R x).seq (S x)) := by
  obtain ⟨T,ht,hs,hf⟩ := h
  obtain ⟨U,hu,gs,gf⟩ := g
  refine ⟨_,ht.seq hu,?_,?_⟩
  · rintro x e a y ⟨⟨n,b⟩,h,g⟩
    obtain ⟨f,hn,h₁,h₂⟩ := hs _ _ _ _ h
    change n = wt _ b + f at hn
    subst n
    obtain ⟨f',hy,g₁,g₂⟩ := gs _ _ _ _ g
    exact ⟨_,hy,by omega,fun he => ⟨b,h₂ (by omega),g₂ (by omega)⟩⟩
  · rintro x e a b ⟨m,h,g⟩
    exact ⟨_,hf _ e _ _ h,gf _ e _ _ g⟩

def guard (p : Pool → Prop) : Action Pool := fun a b => a = b ∧ p a

theorem cut {p : Pool → Prop} (h : ∀ x a, wt (u x) a ≤ wt (w x) a)
    (e : ∀ x a, wt (u x) a = wt (w x) a ↔ p a) :
    Track V w u (fun _ => guard p) := by
  refine ⟨_,Writes.skip,?_,?_⟩
  · rintro x f a _ rfl
    have := h x a
    refine ⟨wt (w x) a - wt (u x) a + f,by dsimp only;omega,by omega,?_⟩
    exact fun he => ⟨rfl,(e x a).mp (by omega)⟩
  · rintro x f a _ ⟨rfl,hp⟩
    rw [(e x a).mpr hp]

def constantVars : (Unit → ℕ) → Prop := fun _ => False
abbrev Fixed (R : Action Pool) := Writes constantVars poolRead (fun _ => R)

theorem track (hw : Small V w) (h : Fixed R) : Track V w w (fun _ => R) := by
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨_,⟨t,ht,ht'⟩,hT⟩ := charge hw (c ())
  have H := hc ()
  let lift (a : Pool) : Vec Ports := coeff a
  -- Extract the exact relation on the physical tuple, including underfunded starts.
  let T (x : X) (s v : SixSlots) := (t x).Run (Sum.elim (fun _ => s.1) (lift s.2))
    (Sum.elim (fun _ => v.1) (lift v.2))
  have inv (s : Vec (Unit ⊕ Ports)) :
      Sum.elim (fun _ => (sixRead s).1) (lift (sixRead s).2) = s := by
    funext j
    rcases j with (⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩) <;> rfl
  have W : Writes V sixRead T := by
    refine ⟨t,ht,fun x => ⟨?_,?_⟩⟩
    · intro a b e; unfold T; rwa [inv,inv]
    · intro a b e
      unfold T at e
      rw [inv] at e
      exact ⟨_,e,rfl⟩
  refine ⟨T,W,?_,?_⟩
  · intro x e a y z
    have K := (ht' x).sound z
    obtain ⟨b,hb,hb'⟩ := (hT x e).full (a := lift a) K
    have hb'' : b = lift y.2 := congrArg Prod.snd hb'
    subst b
    exact ⟨e,(congrArg Prod.fst hb').symm,le_rfl,fun _ => H.sound hb⟩
  · intro x e a b g
    obtain ⟨y,hy,hy'⟩ := H.full (a := lift a) g
    have he : y = lift b := by
      rw [← hy']
      funext j; rcases j with (⟨⟩|⟨⟩|⟨⟩|⟨⟩|⟨⟩) <;> rfl
    subst y
    obtain ⟨z,hz,hz'⟩ := (ht' x).full
      (a := Sum.elim (fun _ => wt (w x) a + e) (lift a)) ((hT x e).sound hy)
    have he' : sixRead z = (wt (w x) b + e,b) :=
      congrArg (fun z : ℕ × Vec Ports => (z.1,poolRead z.2)) hz'
    unfold T
    change (t x).Run _ (Sum.elim (fun _ => (wt (w x) b + e,b).1) (lift (wt (w x) b + e,b).2))
    rw [← he',inv]
    exact hz

end VASS.Six
