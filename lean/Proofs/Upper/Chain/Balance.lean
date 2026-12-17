import Statements.Chain
import Proofs.Upper.Rounding.Guarded

namespace VASS.Ordinary.Central

variable {d : ℕ} {I : Type} {C : I → List (Arc d)} {S U : Finset I} {n m : I → ℕ}
    {G v w : List (Arc d)} {x y z : Config d} {V K E : ℕ}

def Balance (x : Config d) (C : I → List (Arc d)) (n : I → ℕ) (S : Finset I)
    (v : List (Arc d)) (z : Config d) :=
  ∀ j, (z.stock j : ℤ) = x.stock j + effect v j + displacement C n S j

theorem Balance.start : Balance x C n ∅ [] x := by simp [Balance,displacement]

theorem Balance.bridge (h : Balance x C m S v z) (e : Run G z w y) :
    Balance x C m S (v++w) y := by
  intro j
  rw [e.effect_eq,h,effect_append]
  omega

theorem displacement_union [DecidableEq I] (h : Disjoint S U) (j : Fin d) :
    displacement C m (S ∪ U) j = displacement C m S j + displacement C m U j :=
  Finset.sum_union h

theorem Balance.visit [DecidableEq I] (h : Balance x C m S v z) (hd : Disjoint S U) :
    Balance x C m (S ∪ U) (v++w) y ↔
    ∀ j, (y.stock j : ℤ) = z.stock j + effect w j + displacement C m U j := by
  unfold Balance
  apply forall_congr'
  intro j
  rw [displacement_union hd,h,effect_append]
  omega

theorem Plan.balance [DecidableEq I] (h : Plan G x C n V K E S v z) :
    Balance x C n S v z := by
  induction h with
  | start => exact .start
  | bridge _ he _ ih => exact ih.bridge he
  | visit _ _ hd _ _ _ _ _ he _ ih => exact (ih.visit hd).mpr he

theorem edges_union [DecidableEq I] (h : Disjoint S U) :
    edges C m (S ∪ U) = edges C m S + edges C m U :=
  Finset.sum_union h

theorem volume_eq (j : Fin d) :
    Rounding.volume (fun i : U => C i.val) (fun i => m i.val) j = displacement C m U j := by
  unfold Rounding.volume displacement matrix
  rw [Finset.sum_subtype U (p := fun i => i ∈ U) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem total_eq :
    Rounding.total (fun i : U => C i.val) (fun i => m i.val) = edges C m U := by
  unfold Rounding.total edges
  exact (Finset.sum_subtype U (p := fun i => i ∈ U) (fun _ => Iff.rfl) (fun i => m i * (C i).length)).symm

theorem travel_effect (p : ℕ) (T W : List (Arc d)) (j : Fin d) :
    effect (travel p T W) j = (p : ℤ)*effect T j + effect W j := by
  change effect (copies T p ++ W) j = _
  rw [effect_append,effect_copies]

theorem travel_length (p : ℕ) (T W : List (Arc d)) :
    (travel p T W).length = p*T.length + W.length := by
  change (copies T p ++ W).length = _
  rw [List.length_append,copies_length]

end VASS.Ordinary.Central
