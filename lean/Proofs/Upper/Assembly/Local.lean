import Proofs.Upper.Assembly.Rows

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}

structure Agree (A : Assembly d h) (i : Fin h) (b : Bool) (x y : A.X → ℝ) : Prop where
  port : x ∘ A.port i b = y ∘ A.port i b
  aux : x ∘ A.privateVar i b = y ∘ A.privateVar i b

theorem Agree.project (e : A.Agree i b x y) :
    Visits.project (A.endRow i b) x = Visits.project (A.endRow i b) y := by
  rw [end_eq,end_eq,e.port,e.aux]

theorem Agree.test {t : A.Tests i} (e : A.Agree i t.1 x y) :
    evaluate (A.check i t) x = evaluate (A.check i t) y := by
  rw [check_eq,check_eq,e.port,e.aux]

theorem same (e : ∀ b, A.Agree i b x y) : A.system.Same i x y :=
  ⟨(e false).project,(e true).project,fun t => (e t.1).test⟩

def location (i : Fin h) : Bool → Fin (h+1)
  | false => i.castSucc
  | true => i.succ

def owner (A : Assembly d h) : A.X → Fin (h+1)
  | .inl ⟨j,_⟩ => j
  | .inr ⟨i,b,_⟩ => location i b

theorem own_port (i : Fin h) (b : Bool) (k : Fin d) :
    A.owner (A.port i b k) = location i b := by cases b <;> rfl

def left (A : Assembly d h) (i : Fin h) (x : A.X → ℝ) (a : A.X) :=
  if (A.owner a).val ≤ i.val then x a else 0

theorem left_gap (i : Fin h) (j : Fin (h+1)) (x : A.X → ℝ) :
    (A.left i x) ∘ A.gapVar j = if j.val ≤ i.val then x ∘ A.gapVar j else 0 := by
  split <;> rename_i he <;> funext k <;> simp [Function.comp,left,gapVar,owner,he]

theorem retained (e : (location j b).val ≤ i.val) : A.Agree j b (A.left i x) x := by
  constructor
  · funext k
    simp [Function.comp,left,own_port,e]
  · funext k
    simp [Function.comp,left,privateVar,owner,e]

theorem erased (e : i.val < (location j b).val) : A.Agree j b (A.left i x) 0 := by
  constructor
  · funext k
    simp [Function.comp,left,own_port,not_le.mpr e]
  · funext k
    simp [Function.comp,left,privateVar,owner,not_le.mpr e]

theorem kept (e : j.val < i.val) : ∀ b, A.Agree j b (A.left i x) x := by
  intro b
  apply retained
  cases b
  · exact e.le
  · exact e

theorem removed (e : i.val < j.val) : ∀ b, A.Agree j b (A.left i x) 0 := by
  intro b
  apply erased
  cases b
  · exact e
  · exact Nat.lt_succ_of_lt e

theorem cutting (i : Fin h) (x : A.X → ℝ) (hx : ∀ a, 0 ≤ x a) :
    Cut A.mark x (A.left i x) ∧ Cut (A.check i) x (A.left i x) := by
  have he (a) : 0 ≤ A.left i x a ∧ A.left i x a ≤ x a := by
    unfold left
    split <;> simp [hx]
  refine ⟨⟨he,fun t => ?_⟩,he,fun t => ?_⟩
  · rw [mark_eq,mark_eq,left];split <;> simp
  · rcases le_or_gt (location i t.1).val i.val with e|e
    · exact .inr (retained e).test
    · exact .inl ((erased e).test.trans (evaluate_zero _))

end Assembly
end
end VASS.Ordinary.Raw.Terminal
