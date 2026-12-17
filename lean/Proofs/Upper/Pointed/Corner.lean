import Statements.Pointed
import Proofs.Upper.Multiple.Coeff

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem minor_witness (hi : Live G i) (h : ¬Parallel G i j) :
    ∃ u v, SimpleCycle G u ∧ SimpleCycle G v ∧ area i j (effect u) (effect v) ≠ 0 := by
  obtain ⟨u,hu,h₀⟩ := hi
  by_contra! hn
  have eq (z : Stock d) (hz : z ∈ cycleSpace G) :
      (effect u i : ℝ) * z j = (effect u j : ℝ) * z i := by
    unfold cycleSpace at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,hv,rfl⟩ := hz
      have := sub_eq_zero.mp (hn u v hu hv)
      unfold liftRow
      exact_mod_cast this
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,hx,hy]
    | smul t x _ hx =>
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_left_comm _ t,hx,mul_left_comm _ t]
  apply h
  intro z hz he
  have h₁ := eq z hz
  rw [he,mul_zero] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (by exact_mod_cast h₀)

theorem bound_area {x y : Row d} (h₁ : (x i).natAbs ≤ L) (h₂ : (x j).natAbs ≤ L)
    (h₃ : (y i).natAbs ≤ L) (h₄ : (y j).natAbs ≤ L) :
    (area i j x y).natAbs ≤ detSize L := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul h₁ h₄) (Nat.mul_le_mul h₂ h₃)

def corner (L T : ℕ) := detSize (T+L*L)*(L*L)+detSize (T+L*L)*(L*L)+L*L

theorem corner_bound (hl : G.length ≤ L) (hv : BoundUpdates G L) (hg : cycleRank G ≤ 2)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hi : Live G i) (hp : ¬Parallel G i j)
    (h₁ : x.stock i ≤ T) (h₂ : x.stock j ≤ T)
    (h₃ : y.stock i ≤ T) (h₄ : y.stock j ≤ T) (l : Fin d) :
    (effect w l).natAbs ≤ corner L T := by
  obtain ⟨a,b,ha,hb,h⟩ := minor_witness hi hp
  obtain ⟨p,hp⟩ := ha.1
  obtain ⟨q,hq⟩ := hb.1
  obtain ⟨u,hu,hL⟩ := hr.simple
  have hu' (j) := (effect_bound hu.subset j L (fun _ h => hv _ h _)).trans
    (Nat.mul_le_mul_right _ (hL.trans hl))
  have hm (j) (hx : x.stock j ≤ T) (hy : y.stock j ≤ T) :
      (effect (w++u) j).natAbs ≤ T+L*L := by
    rw [effect_append]
    have := hw.effect_eq j
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (by omega) (hu' j))
  have he := cramer hg hi (closed_space hp) (closed_space hq)
    (closed_space (hw.walk.append hu)) h l
  have h₀ : (effect (w++u) l).natAbs ≤
      (area i j (effect a) (effect b) * effect (w++u) l).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have ha' (i) := (ha.size hl hv i).trans (Nat.le_add_left (L*L) T)
  have hb' (i) := (hb.size hl hv i).trans (Nat.le_add_left (L*L) T)
  let D := detSize (T+L*L)
  have ht : (effect (w++u) l).natAbs ≤ D*(L*L)+D*(L*L) := by
    rw [he] at h₀
    apply h₀.trans
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (bound_area (hm i h₁ h₃) (hm j h₂ h₄)
      (hb' i) (hb' j)) (ha.size hl hv l))
      (Nat.mul_le_mul (bound_area (ha' i) (ha' j) (hm i h₁ h₃) (hm j h₂ h₄)) (hb.size hl hv l))
  rw [effect_append] at ht
  have := hu' l
  change (effect w l).natAbs ≤ D*(L*L)+D*(L*L)+L*L
  omega

end VASS.Ordinary.Raw.Plane
