import Proofs.Upper.Minima.Fibres
import Proofs.Upper.Minima.Separated

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}
    {F : ℕ → List (Arc d)} {m : ℕ → Row d}

structure Paths (J : Journey d) (L : ℕ) (F : ℕ → List (Arc d)) : Prop where
  start : F J.start.pc = []
  short : ∀ p, (F p).length ≤ L
  inside : ∀ p, F p ⊆ J.graph
  walk : ∀ p, J.instanceOf.control p → Walk J.graph J.start.pc (F p) p

theorem paths (hh : J.instanceOf.stronglyConnected) (hl : J.graph.length ≤ L) :
    ∃ F, Paths J L F := by
  classical
  have h (p) : ∃ w, (p = J.start.pc → w = []) ∧ w.length ≤ L ∧ w ⊆ J.graph ∧
      (J.instanceOf.control p → Walk J.graph J.start.pc w p) := by
    by_cases hp : p = J.start.pc
    · subst p;exact ⟨[],fun _ => rfl,Nat.zero_le _,by simp,fun _ => .nil _⟩
    by_cases hu : J.instanceOf.control p
    · obtain ⟨w,hw,hm⟩ := (Instance.traffic hh (.inl rfl) hu).simple
      exact ⟨_,fun h => False.elim (hp h),hm.trans hl,hw.subset,fun _ => hw⟩
    exact ⟨[],fun _ => rfl,Nat.zero_le _,by simp,fun h => False.elim (hu h)⟩
  choose F hF using h
  exact ⟨F,(hF _).1 rfl,fun p => (hF p).2.1,fun p => (hF p).2.2.1,fun p => (hF p).2.2.2⟩

def value (h : Fin d → ℕ) (x : Config d) (F : ℕ → List (Arc d)) (p : ℕ) : Row d :=
  fun i => h i*((x.stock i : ℤ) + effect (F p) i)

theorem Paths.shift (hf : Paths J L F) (hh : J.instanceOf.stronglyConnected)
    (hp : Partition J.graph g h) (he : e ∈ J.graph) (hij : g i = g j) :
    value h J.start F e.src i + h i*e.change i - value h J.start F e.dst i =
    value h J.start F e.src j + h j*e.change j - value h J.start F e.dst j := by
  have h₁ : J.instanceOf.control e.src := .inr (.inr ⟨e,he,.inl rfl⟩)
  have h₂ : J.instanceOf.control e.dst := .inr (.inr ⟨e,he,.inr rfl⟩)
  have ha := hp.compare hij ((hf.walk _ h₁).append (Walk.single he)) (hf.walk _ h₂)
    (Instance.traffic hh h₂ (.inl rfl))
  simp only [effect_append,effect_cons,effect_nil,add_zero,mul_add] at ha
  simp only [value,mul_add]
  omega

theorem Paths.displacement (hf : Paths J L F) (hv : BoundUpdates J.graph L)
    (hw : ∀ i, h i ≤ M) (p : ℕ) (i : Fin d) :
    (value h J.start F p i - value h J.start F J.start.pc i).natAbs ≤ M*(L*L) := by
  rw [value,value,hf.start,effect_nil,add_zero,mul_add,add_sub_cancel_left,
    Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (hw i) ((effect_bound (hf.inside p) i L
    (fun _ ha => hv _ ha _)).trans (Nat.mul_le_mul_right _ (hf.short p)))

end VASS.Ordinary.Raw.Minimum
