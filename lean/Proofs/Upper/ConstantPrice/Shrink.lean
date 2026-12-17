import Proofs.Upper.ConstantPrice.Readings

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}
variable [Fintype I] {t' : Term d I J} {F' U' : Frame I}
  {T' : O → I → ℤ} {c' : Finset O}

theorem shrink (hn : Fintype.card I ≤ p) (t : Term d I J) (F : Frame I)
    (L : ℕ) (S : Setup) (hθ : 0 ≤ θ) :
    ∃ U, Shrink t F U (S.removal*L) (nextSpace p L S) (Shorten.threshold S.coeff*θ) := by
  let P (v : I → ℤ) := F.contains v ∧ (∀ i, (v i).natAbs ≤ S.removal*L) ∧
    |evaluate v t.price| ≤ Shorten.threshold S.coeff * θ
  have h₀ : P 0 := by
    refine ⟨fun i => by simp [dot],fun i => by simp,?_⟩
    simpa [evaluate] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Shorten.threshold S.coeff)) hθ
  obtain ⟨U,hv,hg,hp⟩ := price_frame (S.removal*L) P h₀ (fun _ h => h.2.1)
  exact ⟨U,hv.mono (Nat.add_le_add_left
    (box_mono (Nat.mul_le_mul_left 2 hn) hn le_rfl) _),
    fun i => (hg i).1,fun i => (hg i).2.2,fun v hv hb hm => hp v ⟨hv,hb,hm⟩⟩

theorem Shrink.vanish (hu : Shrink t' F' U' (S.removal*L) (nextSpace p L S) (Shorten.threshold S.coeff*θ))
    (ht : t'.Ready L R b) (hw : w ⊆ t'.query.graph) (hl : w.length ≤ S.removal)
    (he : ∀ i, reading (through t' F'.eqs i) w = 0)
    (hp : |t'.price ⬝ᵥ readings t'.map w| ≤ Shorten.threshold S.coeff*θ) :
    ∀ i, reading (through t' U'.eqs i) w = 0 := by
  intro i
  rw [through_read]
  apply hu.contains (t'.vector w) _ _ _ i
  · intro j
    simpa only [through_read,applyInt] using he j
  · exact fun j => (reading_bound hw ht.2.1 j).trans (Nat.mul_le_mul_right L hl)
  · rw [dotProduct_comm] at hp
    exact hp

variable [Fintype O]

theorem Agree.cancel (ha : Agree t' F' T' ρ) (hf : F'.Valid B)
    (he : ∀ i, reading (through t' F'.eqs i) w = 0) :
    t'.price ⬝ᵥ readings t'.map w = ρ ⬝ᵥ readings (through t' T') w := by
  have hv : F'.contains (t'.vector w) := by
    intro i
    simpa only [through_read,applyInt] using he i
  have eq : readings (through t' T') w = liftVec (applyInt T' (t'.vector w)) :=
    funext fun i => congrArg Int.cast (through_read ..)
  rw [eq,dotProduct_comm,dotProduct_comm ρ]
  exact ha.all hf hv

variable [Fintype J]

theorem local_rows (hs : Level S d (Fintype.card I) (Fintype.card J) p L B E M D R)
    (hc : c'.card ≤ p) (ht : Supported T' c') (hf : F'.Valid B)
    (hu : Shrink t' F' U' (S.removal*L) (nextSpace p L S) (Shorten.threshold S.coeff*θ))
    (ha : Agree t' F' T' ρ) (hr : t'.Ready L R b)
    (hk : t'.query.guard.card ≤ S.counters) (hm : t'.query.Small M) :
    LocalRows S t' c' (through t' T') (through t' F'.eqs) (through t' U'.eqs) ρ b θ p M R := by
  have outside := fun i hi => through_zero t' T' (ht.outside i hi)
  have hA := through_le hs.width ht.fits hr hs.copy
  have hV := through_le hs.width hf.equations hr hs.equations
  have hU := through_le hs.width hu.valid.equations hr le_rfl
  have hI : (univ : Finset I).card ≤ p := by simpa using hs.width
  refine ⟨hr.mono hs.input,hk,hm,hc,outside,hA,hV,?_,?_,fun _ _ _ => ha.cancel hf,
    fun _ hw hl => hu.vanish hr hw hl⟩
  · intro e he
    exact (Nat.add_le_add (norm_bound hc (fun i hi => congrFun (outside i hi) e)
      (fun i => hA i e he)) (norm_bound hI (by simp) (fun i => hV i e he))).trans hs.old
  · intro e he
    exact (norm_bound hI (by simp) (fun i => hU i e he)).trans hs.new

end VASS.Ordinary.Travel.Pricing
