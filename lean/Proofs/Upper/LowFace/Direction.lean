import Statements.SideSign
import Proofs.Upper.LowFace.Separation
import Proofs.Upper.FaceGrowth.Section

/-! Subtract a representative of the retained coordinates. A single
omitted coordinate determines the scalar on the remaining line. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L c : ℕ} {A B : ℝ} {b : Stock d}


theorem side_line (hs : S ⊆ T) (hr : rankOn K S + 1 = rankOn K T)
    (hb : b ∈ silentSpace K S) (hp : ∀ i ∈ T \ S, 0 < b i)
    (hx : x ∈ silentSpace K S) : ∃ a : ℝ, ∀ i ∈ T, x i = a * b i := by
  by_cases h : (T \ S).Nonempty
  · obtain ⟨i,hi⟩ := h
    have h' := (hp i hi).ne'
    have hu : insert i S ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hs
    have hd := (rank_iff hu).mp (extra_rank hs hr hb hi h')
    refine ⟨x i / b i,hd x hx.1 ((x i / b i) • b) (K.smul_mem _ hb.1) ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (div_mul_cancel₀ _ h').symm
    simp [hx.2 _ hj,hb.2 _ hj]
  refine ⟨0,fun i hi => ?_⟩
  have hi' : i ∈ S := by
    by_contra h'
    exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,h'⟩⟩
  rw [hx.2 _ hi',zero_mul]

theorem side_sign : SideSign := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily f) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have hone : Bounds.Within (elementaryFamily f) (fun _ => 1) := .const 1
  obtain ⟨c,hc⟩ := hone.add (hd.mul (hm.mul hone))
  refine ⟨c,?_⟩
  intro d L H W T S K hs hu hr hb z hz
  obtain ⟨b,hb,hp⟩ := hb
  have hv : ∀ i ∈ S, 0 ≤ variation z i := fun _ _ => abs_nonneg _
  have hn := mass_nonneg hv
  obtain ⟨y,hy,he,hy'⟩ := small_section hs hz hn (fun i hi => le_mass hi hv)
  have hd : z-y ∈ silentSpace K S :=
    ⟨K.sub_mem hz hy,fun i hi => sub_eq_zero.mpr (he i hi)⟩
  obtain ⟨a,ha⟩ := side_line hu hr hb hp hd
  have hf (i) : |y i| ≤ (elementary c (d+L) : ℝ) * mass S (variation z) :=
    (hy' i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc (d,L))) hn)
  rcases le_total 0 a with hl | hl
  · left
    intro i hi
    have hh := ha i (Finset.mem_sdiff.mp hi).1
    rw [Pi.sub_apply] at hh
    linarith only [hh,(abs_le.mp (hf i)).1,mul_nonneg hl (hp i hi).le]
  · right
    intro i hi
    have hh := ha i (Finset.mem_sdiff.mp hi).1
    rw [Pi.sub_apply] at hh
    linarith only [hh,(abs_le.mp (hf i)).2,mul_nonpos_of_nonpos_of_nonneg hl (hp i hi).le]

end VASS.Ordinary.Raw.Terminal.Redemption
