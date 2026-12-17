import Proofs.Upper.FirstHit.Earliest

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}


theorem Sections.increase (h : Sections G b H R p q S x y u v)
    (hy : ∀ i ∈ S, y i ≤ b' i) : Sections G b H R p q S x b' u v := by
  induction h generalizing b' with
  | tail hw hv hn hl ht =>
    exact .tail hw hv hn (hl.increase hy)
      fun i hi => (ht i hi).trans (add_le_add (hy _ hi) le_rfl)
  | step U hne hs hu hv hp hno hl hb _ ih =>
    refine .step U hne hs hu hv hp hno (hl.increase hy) ?_ (ih ?_)
    · intro i hi
      exact (hb _ hi).trans (add_le_add (hy _ (hs hi)) le_rfl)
    · intro i hi
      exact add_le_add (hy _ (Finset.mem_sdiff.mp hi).1) le_rfl

theorem SectionPlan.mono (h : SectionPlan G p q S I x b f w H T K A)
    (ht : R ≤ T) (hk : K ≤ P) (ha : A ≤ B) : SectionPlan G p q S I x b f w H R P B := by
  refine ⟨h.direction.mono hk,?_⟩
  intro m hm
  obtain ⟨v,hv,he⟩ := h.travel m (hm.trans ht)
  exact ⟨v,hv.increase (fun _ _ => clip_mono ha _ _),he.mono hk ha⟩

theorem SectionPlan.last (h : Capped G p q S I x b f T K A) (hw : Walk G p w q)
    (hn : ∀ i ∈ S, ¬Reaches x w i H) : SectionPlan G p q S I x b f w H T K A := by
  refine ⟨h.direction,?_⟩
  intro R hr
  obtain ⟨v,hv,he,hm⟩ := h.travel R hr
  exact ⟨v,.tail hw hv hn he.legal he.small,hm⟩

theorem SectionPlan.join (h : SectionPlan G r q (S \ U) (I ∩ (S \ U))
    (x + effect u) b g₂ w H T K A)
    (hu : U ⊆ S) (hne : U.Nonempty) (hi : I ⊆ S) (hw : Walk G p u r)
    (he : ∀ i ∈ S, Before x u i H) (hno : ∀ i ∈ S \ U, ¬Reaches x u i H)
    (hb : ∀ i ∈ S, b i ≤ B)
    (hc : Capped G p r S U x (clip (x + effect u) A) g₁ (request K A B 0 T) M D) :
    SectionPlan G p q S I x b ((1+K) • g₁ + g₂) (u ++ w) H T (M*(1+K)+K)
      (M*(A+B)+D+A) := by
  have hd := hc.direction.pay h.direction (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have hj : I ⊆ U ∪ I ∩ (S \ U) := by
    intro i hm
    by_cases h' : i ∈ U
    · exact Finset.mem_union_left _ h'
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm,Finset.mem_sdiff.mpr ⟨hi hm,h'⟩⟩)
  refine ⟨⟨hd.origin,hd.norm,hd.sign,fun _ hi => hd.gain _ (hj hi)⟩,?_⟩
  intro R hr
  obtain ⟨v,hv,hv',hm⟩ := hc.travel _ (request_mono _ _ _ _ hr)
  obtain ⟨t,ht,ht'⟩ := h.travel _ hr
  have hx : ∀ i ∈ S, clip x D i ≤ clip x (M*(A+B)+D+A) i :=
    fun _ _ => clip_mono (by omega) _ _
  have hl := hv'.mono hu hx
  rw [request,add_zero] at hm
  have hf := (hm.shift hc.direction.norm).scale.join ht'
  refine ⟨v ++ t,.step U hne hu hw hv he hno hl.legal ?_
    (ht.increase fun _ ha => hl.small _ (Finset.mem_sdiff.mp ha).1),hf⟩
  intro i hi
  have hg := hl.large i hi
  rw [request,add_zero,Nat.add_mul,Nat.one_mul] at hg
  have := hb i (hu hi)
  have := ht'.price
  omega

end VASS.Ordinary.Travel
