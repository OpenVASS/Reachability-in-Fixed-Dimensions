import Proofs.Upper.FaceCut.Plain
import Proofs.Upper.LowFace.Piece
import Proofs.Upper.RangeService.Pair

/-! At rank three, a nontrivial piece from a proper rank drop can be
selected on at most one projected dimension unless its entrance is
already on a low face. The available line gives the actual sites. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

def Down (V : Space d) (T : Finset (Fin d)) (t F : ℕ) (β : ℝ) :=
  ∀ (R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)), R ⊂ T → rankOn V R < rankOn V T →
    x ∈ V → Ledger.Paid T x p → mass T x ≤ F*β → (∀ S, ¬ LowFace V T S x β) →
    ((p.length=1 ∧ R=∅) ∨ (∀ i ∈ T \ R, (t:ℝ) * Ledger.travel T p ≤ x i)) →
    ∃ S ⊆ T, rankOn V S ≤ 1 ∧ FreeOrder (T \ S) x p

theorem down_rank :
    ∃ c, ∀ {d L F : ℕ} (H : Space d) (W T : Finset (Fin d)) (β : ℝ),
      SmallSpace H L → rankOn (silentSpace H W) T = 3 → 1 ≤ F →
      Down (silentSpace H W) T (elementary c (d+L)*F+1) F β := by
  obtain ⟨c,hc⟩ := low_piece
  refine ⟨c,?_⟩
  intro d L F H W T β hh ht hF R x p hr hd hx hp hm hno he
  rcases he with ⟨hl,rfl⟩|he
  · refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · apply (full_on_support (projected_support _ _)).1.trans
      simp
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [Finset.sdiff_empty]
    exact hp.isolated
  obtain ⟨_,S,hS,b,hb,_,hpos,hlo⟩ := hc (u := 1) H W T R x p β hh hr hx hp le_rfl hF
    (by simp) hm he
  have hsub := hS.trans hr.1
  refine ⟨S,hsub,?_,?_⟩
  · by_contra h
    have hrank := rankOn_mono (silentSpace H W) hS
    have hs : S.Nonempty := Finset.card_pos.mp <|
      (show 0 < rankOn (silentSpace H W) S by omega).trans_le
        (full_on_support (projected_support _ _)).1
    exact hno S ⟨hsub,by omega,⟨b,hb.direction,hpos hs⟩,by simpa using hlo [] List.nil_prefix⟩
  intro i hi
  have h := hb.safe i hi
  rw [Pi.sub_apply] at h
  have hv := hb.large i hi
  norm_num at hv
  linarith only [h,hv,travel_nonneg T p]

theorem select_down {t F : ℕ} (hd : Down V T t F β) (hl : G.length ≤ M)
    (hv : BoundUpdates G M) (ht : ∃ z ∈ V, Available T z)
    (he : SpareEases V T t x p n) (hp : Ledger.Paid T x p) (ho : OfferedList G C a b p)
    (hno : BeforeFace V T β x p) (hc : ∀ u, u <+: p → mass T (x+u.sum) ≤ F*β) :
    Service G C T x a b M h (n*(4*d+2)) p := by
  induction he generalizing a with
  | nil =>
    cases ho with
    | nil hab =>
      rw [zero_mul]
      exact Service.nil hab (fun _ hi => hp.start hi)
  | @cons x p q n R hn hr hrank hx hm _ hh _ _ ih =>
    obtain ⟨i,_,_,h₁,h₂⟩ := offered_split ho
    have ha : ∀ S, ¬ LowFace V T S x β := by
      simpa using hno [] (p++q) rfl (by simp [hn])
    obtain ⟨S,hs,hst,hf⟩ := hd R x p hr hrank hx hp.first (by simpa using hc [] List.nil_prefix)
      ha (hh.imp_right And.left)
    obtain ⟨z,hz,hav⟩ := ht
    have hA : Available S z := ⟨hav.1,fun k hk => hav.2 k (hs hk)⟩
    have hleft := (line_service (h := h) hl hv h₁ (hp.first.sub hs) hm hst ⟨z,hz,hA⟩).restore hf
    have hright := ih hp.last h₂ hno.tail (by
      intro u hu
      simpa only [List.sum_append,add_assoc] using hc (p++u) ((List.prefix_append_right_inj p).mpr hu))
    rw [Nat.succ_mul,Nat.add_comm]
    exact hleft.append hright

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
