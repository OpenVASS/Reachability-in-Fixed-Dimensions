import Proofs.Complexity.Numerical

/-! Evaluation bounds, including the work inside nested bounded sums. -/

namespace VASS.Numerical

open Bounds Function

variable {X Y Z : Type} {k : ℕ} (hk : 3 ≤ k)

def family (hk : 3 ≤ k) (s : Y → ℕ) : Family Y :=
  ⟨fun i y => pad k i (s y),fun c y => (prev hk).grow c (s y)⟩

abbrev Small (hk : 3 ≤ k) (s f : Y → ℕ) := Within (family hk s) f

theorem small_comp {s f : Y → ℕ} (h : Small hk s f) (g : Z → Y) :
    Small hk (s ∘ g) (f ∘ g) := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,fun z => h (g z)⟩

theorem small_pred {s f : Y → ℕ} (h : Small hk s f) :
    Small hk s (fun y => F (k-1) (f y)) := by
  obtain ⟨i,h⟩ := h
  exact ⟨i+1,fun y => (F_mono _ (h y)).trans (pad_step _ _ _)⟩

theorem small_sum {s n : Y → ℕ} {p : Y × ℕ → ℕ} (hn : Small hk s n)
    (hp : Small hk (s ∘ Prod.fst) (fun u : Y × ℕ => p (u.1,min u.2 (n u.1)))) :
    Small hk s (fun y => sum (fun i => p (y,i)) (n y)) := by
  obtain ⟨j,h⟩ := hp
  have he : Small hk s (fun y => pad k j (s y)) := ⟨j,fun _ => le_rfl⟩
  apply (hn.mul he).lower
  intro y
  apply sum_le
  intro i hi
  have g : p (y,min i (n y)) ≤ pad k j (s y) := h (y,i)
  rwa [min_eq_left hi.le] at g

theorem Eval.bounds {V : (X → ℕ) → Prop} {f a : X → ℕ} (h : Eval k V f a)
    (u : Y → X) (s : Y → ℕ) (hv : ∀ g, V g → Small hk s (g ∘ u)) :
    Small hk s (f ∘ u) ∧ Small hk s (a ∘ u) := by
  induction h generalizing Y with
  | var h => exact ⟨hv _ h,(hv _ h).add (.const 1)⟩
  | const n => exact ⟨.const _,.const _⟩
  | @op X V o f g a b _ _ ih ig =>
    obtain ⟨hf,ha⟩ := ih u s hv
    obtain ⟨hg,hb⟩ := ig u s hv
    have hr : Small hk s (fun y => o.apply (f (u y)) (g (u y))) := by
      cases o with
      | add => exact hf.add hg
      | sub => exact hf.lower fun _ => Nat.sub_le _ _
      | mul => exact hf.mul hg
      | pow => exact hf.pow hg
    exact ⟨hr,(ha.add hb).add ((((hf.add hg).add hr).add (.const 2)).pow (.const 4))⟩
  | pred _ ih =>
    obtain ⟨hf,ha⟩ := ih u s hv
    have hg := small_pred hk hf
    exact ⟨hg,ha.add (((hg.add (.const 2)).pow (.const (2*(k-1)+1))).lower
      (fun _ => expansion_le _ _))⟩
  | @total X V n a p b _ _ ih ig =>
    obtain ⟨hn,ha⟩ := ih u s hv
    let shift : Y × ℕ → X × ℕ := fun y => (u y.1,min y.2 (n (u y.1)))
    have he : ∀ f, index V f → Small hk (s ∘ Prod.fst) (f ∘ shift) := by
      rintro f (rfl | ⟨g,hg,rfl⟩)
      · exact (small_comp hk hn Prod.fst).lower fun _ => min_le_right _ _
      · exact small_comp hk (hv _ hg) Prod.fst
    obtain ⟨hp,hb⟩ := ig shift (s ∘ Prod.fst) he
    have hp' := small_sum hk (p := fun y : Y × ℕ => p (u y.1,y.2)) hn hp
    have hb' := small_sum hk (p := fun y : Y × ℕ => b (u y.1,y.2)) hn hb
    exact ⟨hp',(ha.add hb').add ((hn.add (.const 1)).mul
      (((hn.add hp').add (.const 2)).pow (.const 2)))⟩

theorem encode_lt (w : Word) : encode w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [encode,List.length_cons,pow_succ _ (w.length+1)]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

include hk in
theorem work_bound {f : Word → ℕ} (h : Computes k wordVars f) :
    PredecessorTime k f := by
  obtain ⟨t,h⟩ := h
  have hn : Small hk (List.length (α := Bool)) List.length := ⟨0,fun _ => le_rfl⟩
  have hv : ∀ g, wordVars g → Small hk List.length (g ∘ id) := by
    rintro g (rfl | rfl)
    · exact ((Within.const 2).pow (hn.add (.const 1))).lower (fun w => (encode_lt w).le)
    · exact hn
  obtain ⟨hf,ht⟩ := h.bounds hk id List.length hv
  obtain ⟨c,hc⟩ := ht.add hf
  exact ⟨t,c,h,hc⟩

end VASS.Numerical
