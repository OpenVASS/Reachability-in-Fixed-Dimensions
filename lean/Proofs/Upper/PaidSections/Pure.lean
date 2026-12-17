import Proofs.Upper.PaidSections.Silent

/-! In a one-dimensional restriction kernel, any letter admitting a ray
with positive pairing on one coordinate admits the entire net residual.
The zero residual needs only a nonempty letter set. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


open Linear.Grouping

variable {H : Space d} {I : Letter d P} {i : Fin d} {v : Stock d}

theorem pure_scale {L : Space d} (hl : dimension L = 1) (hv : v ∈ L) (hz : z ∈ L)
    (hp : 0 < z i * v i) : ∃ c : ℝ, 0 ≤ c ∧ c • v = z := by
  let u : L := ⟨v,hv⟩
  have hu : u ≠ 0 := by
    intro he
    have h : v = 0 := congrArg Subtype.val he
    simp [h] at hp
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hl ⟨z,hz⟩
  have he : c • v = z := congrArg Subtype.val hc
  refine ⟨c,?_,he⟩
  rw [← he,Pi.smul_apply,smul_eq_mul,mul_assoc] at hp
  by_contra! hn
  exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le (mul_self_nonneg _))

theorem net_silent (hg : cycleSpace G ≤ H) (hc : Visits G A a b cs)
    (ha : Assigned Visit.letter Letter.generates cs r) :
    r.sum ∈ silentSpace H A.waiting := by
  have hv := assigned_silent hg hc ha
  clear ha
  induction r with
  | nil => exact Submodule.zero_mem _
  | cons v r ih =>
    rw [List.sum_cons]
    exact Submodule.add_mem _ (hv _ List.mem_cons_self)
      (ih (fun _ h => hv _ (List.mem_cons_of_mem _ h)))

theorem PaidBlock.admit_of_ray (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hc : Visits G A a k (cs++us++es)) (hg : cycleSpace G ≤ H)
    (hr : rankOn (silentSpace H A.waiting) R + 1 = dimension (silentSpace H A.waiting))
    (hf : Greedy.Full Visit.letter Ω es) (hi : I ∈ Ω) (hv : I.admits v)
    (hz : ∀ j ∈ R, v j = 0) (hp : 0 < r.sum i * v i) :
    ∃ I ∈ Ω, Letter.admits I r.sum := by
  obtain ⟨C,hC,rfl⟩ := hf I hi
  have hvalid := (hc.mem (List.mem_append_right _ hC)).2.2
  have hm : v ∈ silentSpace H A.waiting := by
    obtain ⟨Y,hY,he⟩ := hvalid.pool 0 (zero_raised G A _) v hv
    rw [← he]
    exact Redemption.silent_site hg hY
  let L := silentSpace (silentSpace H A.waiting) R
  have hdim : dimension L = 1 := by
    have hh := rank_sum (silentSpace H A.waiting) R
    unfold L
    omega
  obtain ⟨c,hc,he⟩ := pure_scale hdim ⟨hm,hz⟩ ⟨net_silent hg hc h.large,h.zero⟩ hp
  exact ⟨_,hi,he ▸ hv.scale hc⟩

theorem PaidBlock.admit_zero (hΩ : Ω.Nonempty) (hz : r.sum = 0) :
    ∃ I ∈ Ω, Letter.admits I r.sum := by
  obtain ⟨I,hi⟩ := hΩ
  exact ⟨I,hi,hz.symm ▸ (Conic.zero I.generates)⟩

theorem PaidBlock.no_ray (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hc : Visits G A a k (cs++us++es)) (hg : cycleSpace G ≤ H)
    (hr : rankOn (silentSpace H A.waiting) R + 1 = dimension (silentSpace H A.waiting))
    (hf : Greedy.Full Visit.letter Ω es) (hΩ : Ω.Nonempty)
    (hn : ¬ ∃ I ∈ Ω, Letter.admits I r.sum) :
    r.sum ≠ 0 ∧ ∀ i ∈ T \ R, ∀ I ∈ Ω, ∀ v, Letter.admits I v →
      (∀ j ∈ R, v j = 0) →
      (0 < r.sum i → v i ≤ 0) ∧ (r.sum i < 0 → 0 ≤ v i) := by
  refine ⟨fun hz => hn (PaidBlock.admit_zero hΩ hz),?_⟩
  intro i _ I hi v hv hz
  have hh (hp : 0 < r.sum i * v i) : False :=
    hn (h.admit_of_ray hc hg hr hf hi hv hz hp)
  exact ⟨fun h => le_of_not_gt (fun h' => hh (mul_pos h h')),
    fun h => le_of_not_gt (fun h' => hh (mul_pos_of_neg_of_neg h h'))⟩

end VASS.Ordinary.Raw.Terminal.Retain
