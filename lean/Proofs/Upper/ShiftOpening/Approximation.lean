import Proofs.Upper.ShiftOpening.Section
import Statements.ShiftOpening

/-! The low waiting coordinates and the affine level yield a uniformly
bounded adjustment of the entire opening to the silent space. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {r : ℕ}
variable {P B k L M s t h U E : ℕ} {G : List (Arc d)} {J W : Finset (Fin d)}
    {C : Chunk d} {X : Stocking d}

namespace Shift

theorem small_cycles (hp : P ≤ L) (hg : G.length ≤ L) (hu : BoundUpdates G P) :
    SmallSpace (cycleSpace G) (L*L) := by
  let S := {a : Row d | ∃ c, SimpleCycle G c ∧ effect c = a}
  have he : liftRow '' S = Journey.effects G := by
    ext v
    constructor
    · rintro ⟨a,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨_,hc,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨effect c,⟨_,hc,rfl⟩,rfl⟩
  refine ⟨S,?_,by rw [he];rfl⟩
  rintro a ⟨c,hc,rfl⟩ i
  obtain ⟨_,hw⟩ := hc.1
  exact (effect_bound hw.subset i _ (fun _ ha => hu _ ha i)).trans
    (Nat.mul_le_mul (hc.length_le.trans hg) hp)

theorem approximate {K : Space d} (hs : SmallSpace K M) (hk : K ≤ H)
    (hr : rankOn K W = rankOn H W) (hl : Level H E X) (hu : ∀ i ∈ W, X i ≤ U) :
    ∃ z ∈ silentSpace H W, ∀ i, |(X i : ℝ) - z i| ≤ ((E + cost d M (U+E) : ℕ) : ℝ) := by
  obtain ⟨a,ha,hx⟩ := hl
  have hm : K.map (mask W) = H.map (mask W) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_mono hk) hr.ge
  have hv : mask W (liftMark X - a) ∈ K.map (mask W) := by
    rw [hm]
    exact ⟨_,hx,rfl⟩
  obtain ⟨v,hv,he⟩ := hv
  have hb (i) (hi : i ∈ W) : |v i| ≤ ((U+E : ℕ) : ℝ) := by
    have hv' := congrFun he i
    simp only [mask_apply,if_pos hi,Pi.sub_apply,liftMark] at hv'
    rw [hv',Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact Nat.cast_le.mpr (hu i hi)) (ha i))
  obtain ⟨w,hw,hw',hw''⟩ := section_of_small hs hv hb
  refine ⟨liftMark X - a - w,⟨H.sub_mem hx (hk hw),mask_zero.mp ?_⟩,?_⟩
  · rw [map_sub,hw',he,sub_self]
  · intro i
    simp only [Pi.sub_apply,liftMark,Nat.cast_add]
    rw [show (X i : ℝ) - (X i - a i - w i) = a i + w i by ring]
    exact (abs_add_le _ _).trans (add_le_add (ha i) (hw'' i))

theorem pad (hz : z ∈ H) (hx : ∀ i, |(X i : ℝ) - z i| ≤ M)
    {a : Stocking d} (ha : Linear.Bounded B a) (ha' : liftMark a ∈ H)
    (hp : Available D (liftMark a)) (E : ℕ) :
    ∃ y ∈ H, ∀ i ∈ D, (X i : ℝ) + E ≤ y i ∧ y i ≤ (X i : ℝ) + (M + (E+M)*B : ℕ) := by
  refine ⟨z + ((E+M : ℕ) : ℝ) • liftMark a,H.add_mem hz (H.smul_mem _ ha'),?_⟩
  intro i hi
  have hl : 1 ≤ (a i : ℝ) := by
    have hp' : (0 : ℝ) < a i := hp.2 i hi
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hp') : 1 ≤ a i)
  have hu : (a i : ℝ) ≤ B := Nat.cast_le.mpr (ha i)
  have ht := abs_le.mp (hx i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,liftMark,Nat.cast_add,Nat.cast_mul]
  have hn : (0 : ℝ) ≤ (E : ℝ) + M := by positivity
  constructor
  · linarith [le_mul_of_one_le_right hn hl]
  · linarith [mul_le_mul_of_nonneg_left hu hn]

end Shift
end VASS.Ordinary.Raw.Terminal.Redemption
