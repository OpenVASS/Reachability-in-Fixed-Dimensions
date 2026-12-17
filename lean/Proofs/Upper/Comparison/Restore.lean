import Statements.Comparison
import Proofs.Upper.Served.Boost
import Proofs.Upper.Line.Guards
import Proofs.Upper.Literal.Free

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {j : Fin d} {a b m n M D E : ℕ} {π : Price d}

theorem unboost_run (hw : Run G (boost x i n) w (boost y i n))
    (hl : ∀ u v z, Run G (boost x i n) u z → Run G z v (boost y i n) → n ≤ z.stock i) :
    Run G x w y := by
  refine Line.run_of hw.walk ?_ ?_
  · intro j
    have := boost_effect x y i j n
    have := hw.effect_eq j
    change (y.stock j : ℤ) = x.stock j + effect w j
    omega
  · rintro u v rfl j _
    obtain ⟨z,hu,hv⟩ := hw.cut
    have he := hu.effect_eq j
    change 0 ≤ (x.stock j : ℤ) + effect u j
    by_cases e : j = i
    · subst j
      rw [boost_same] at he
      have := hl u v z hu hv
      omega
    · rw [boost_other _ _ e] at he
      omega

namespace Comparison

theorem high (h : Comparison π G i j M) (hij : i ≠ j)
    (hm : M ≤ π.level x) (hw : Run G (boost x i n) w (boost y i n)) :
    Run G x w y := by
  obtain ⟨a,b,ha,_,hf⟩ := h.form
  refine unboost_run hw ?_
  intro u v z hu _
  have he := h.proper.mono hu
  unfold Price.level at hm he
  rw [hf] at hm
  rw [hf,hf,boost_same,boost_other _ _ hij.symm,Nat.cast_add,mul_add] at he
  change (a : ℤ)*x.stock i + (a : ℤ)*n - (b : ℤ)*x.stock j - π.potential x.pc ≤ _ at he
  have := h.small.2 z.pc
  have hb : (0 : ℤ) ≤ (b : ℤ)*z.stock j := by positivity
  have : (a : ℤ)*n ≤ (a : ℤ)*z.stock i := by omega
  exact_mod_cast le_of_mul_le_mul_left this (by exact_mod_cast ha : (0 : ℤ) < a)

theorem low (h : Comparison π G i j M) (hij : i ≠ j)
    (hm : π.level y ≤ 0) (hw : Run G (boost x j n) w (boost y j n)) :
    Run G x w y := by
  obtain ⟨a,b,_,hb,hf⟩ := h.form
  refine unboost_run hw ?_
  intro u v z _ hv
  have he := h.proper.mono hv
  unfold Price.level at hm he
  rw [hf] at hm
  rw [hf,hf,boost_same,boost_other _ _ hij,Nat.cast_add,mul_add] at he
  change _ ≤ (a : ℤ)*y.stock i - ((b : ℤ)*y.stock j + (b : ℤ)*n) - π.potential y.pc at he
  have := h.sign z.pc
  have ha : (0 : ℤ) ≤ (a : ℤ)*z.stock i := by positivity
  have : (b : ℤ)*n ≤ (b : ℤ)*z.stock j := by omega
  exact_mod_cast le_of_mul_le_mul_left this (by exact_mod_cast hb : (0 : ℤ) < b)

end Comparison

theorem remove_boost : RemoveBoost := by
  intro d G i j π M hij h x y w n
  exact ⟨h.high hij,h.low hij⟩

end VASS.Ordinary.Raw
