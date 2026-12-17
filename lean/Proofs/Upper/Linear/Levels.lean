import Proofs.Upper.Linear.Directions
import Statements.Levels
import Proofs.Upper.Padding

/-! The prescribed-level alternative, including a uniform elementary
bound on the threshold and on the integral direction. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {X q : ℕ}
    {x : I → ℕ} {r : I → ℤ}

theorem OnLevel.small (h : OnLevel A r q x) (ha : Fits X A) (hr : ∀ i, (r i).natAbs ≤ X)
    (hq : 0 < q) : SmallReadings (levelSize (Fintype.card I) X) A x := by
  intro j
  have he : ((q : ℤ)*read (A j) x).natAbs ≤ Fintype.card I*(X*X) := by
    rw [h j]
    apply sum_abs_le
    intro i
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (ha j i) (hr i)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact (Nat.le_mul_of_pos_left _ hq).trans (he.trans (by unfold levelSize;omega))

theorem level_alternative : LevelAlternative := by
  classical
  intro I J P _ _ X A r q W D ha hr hq B
  by_cases h : ∃ i ∈ D, ∀ p x, OnLevel A (r p) (q p) x → (∀ j ∈ W, x j ≤ X) → x i ≤ B
  · exact .inl h
  push Not at h
  right
  let M := levelSize (Fintype.card I) X
  have hm : X ≤ M := by unfold M levelSize;omega
  apply separate_hits M A W D (by unfold M levelSize;omega) (fun j i => (ha j i).trans hm)
  intro i hi
  obtain ⟨p,x,hl,hw,hx⟩ := h i hi
  exact ⟨x,hl.small ha (hr p) (hq p),fun j hj => (hw j hj).trans hm,hx⟩

open VASS.Ordinary Bounds

theorem threshold_elementary :
    ∃ c, ∀ d m X, (d+1)*threshold d m X ≤ elementary c (d+m+X) := by
  let T := ℕ × ℕ × ℕ
  let D : T → ℕ := Prod.fst
  let R : T → ℕ := fun t => t.2.1
  let H : T → ℕ := fun t => t.2.2
  let size : T → ℕ := fun t => D t + R t + H t
  let B : Family T := ⟨fun c t => elementary c (size t),fun c t => elementary_step c _⟩
  have hs : Within B size := ⟨0,fun _ => le_rfl⟩
  have hd : Within B D := hs.lower (fun t => by unfold size;omega)
  have hm : Within B R := hs.lower (fun t => by unfold size;omega)
  have hx : Within B H := hs.lower (fun t => by unfold size;omega)
  have h₁ := hd.add (.const 1)
  have hl := ((hd.mul (hx.mul hx)).add hx).add (.const 1)
  have hb := (((Within.const 2).mul (h₁.mul hl)).add (.const 1)).pow (hm.add hd)
  obtain ⟨c,hc⟩ := h₁.mul hb
  exact ⟨c,fun d m X => hc (d,m,X)⟩

end VASS.Linear
