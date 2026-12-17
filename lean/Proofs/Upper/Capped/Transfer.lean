import Statements.Capped
import Proofs.Upper.HighTravel.Itinerary

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}


theorem changes_effort (h : changes u = changes v) : effort u = effort v := by
  have he := congrArg (fun l => (List.map
    (fun b : Row d => 1 + Finset.univ.sup (fun i => (b i).natAbs)) l).sum) h
  simp only [changes,List.map_map] at he
  exact he

theorem changes_cut (h : changes u = changes v) (e : u = w ++ t) :
    ∃ a b, v = a ++ b ∧ changes w = changes a := by
  rw [e,changes,changes,List.map_append] at h
  obtain ⟨a,b,hv,hw,_⟩ := List.map_eq_append_iff.mp h.symm
  exact ⟨a,b,hv,hw.symm⟩

theorem changes_legal (h : changes u = changes v) (hl : Legal S x u) : Legal S x v := by
  intro a b e i hi
  obtain ⟨s,t,he,ha⟩ := changes_cut h.symm e
  rw [changes_effect ha]
  exact hl s t he i hi

theorem Reaches.transfer (h : Reaches x u i B) (he : changes u = changes v) :
    Reaches x v i B := by
  obtain ⟨a,b,e,ht⟩ := h
  obtain ⟨s,t,hv,ha⟩ := changes_cut he e
  exact ⟨s,t,hv,by rw [← changes_effect ha];exact ht⟩

theorem Reaches.mono (h : Reaches x w i B) (ha : A ≤ B) : Reaches x w i A := by
  obtain ⟨s,t,e,ht⟩ := h
  exact ⟨s,t,e,(Int.ofNat_le.mpr ha).trans ht⟩

theorem Meets.mono (h : Meets S I x b R w) (hi : I ⊆ S) (he : ∀ i ∈ S, x i ≤ y i) :
    Meets S I y b R w :=
  ⟨h.legal.increase he,fun _ hm => (h.small _ hm).trans (add_le_add (he _ hm) le_rfl),
    fun _ hm => (h.large _ hm).trans (add_le_add (he _ (hi hm)) le_rfl)⟩

theorem Meter.transfer (h : Meter x u R K A) (he : changes u = changes v) :
    Meter x v R K A :=
  ⟨by rw [← changes_effort he];exact h.price,by rw [← changes_effect he];exact h.error⟩

theorem clip_mono (h : A ≤ B) (x : Row d) (i : Fin d) : clip x A i ≤ clip x B i :=
  min_le_min le_rfl (Int.ofNat_le.mpr h)

theorem Capped.mono (h : Capped G p q S I x b y T K A) (hi : I ⊆ S)
    (ht : R ≤ T) (hk : K ≤ P) (ha : A ≤ B) : Capped G p q S I x b y R P B := by
  refine ⟨h.direction.mono hk,?_⟩
  intro m hm
  obtain ⟨w,hw,he,hf⟩ := h.travel m (hm.trans ht)
  exact ⟨w,hw,he.mono hi (fun _ _ => clip_mono ha _ _),hf.mono hk ha⟩

theorem Comparison.mono (h : Comparison G p q S I x b w B) (he : A ≤ B) :
    Comparison G p q S I x b w A :=
  { h with hits := fun _ hm => (h.hits _ hm).mono he }

theorem Generated.project (h : Generated (Store.product G (Eliminate.unit i) B) x) :
    Generated G x ∧ x i = 0 := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | cycle hw =>
    have hp := Store.project_walk (List.Subset.refl _) hw
    have he := (fit_product hw).2
    have ht := Generated.cycle hp
    rw [Store.projection] at ht
    exact ⟨ht,by omega⟩
  | add _ _ ih ig => exact ⟨.add ih.1 ig.1,by rw [Pi.add_apply,ih.2,ig.2,add_zero]⟩
  | scale m _ ih => exact ⟨.scale m ih.1,by rw [scale_read,ih.2,mul_zero]⟩

end VASS.Ordinary.Travel
