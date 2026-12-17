import Proofs.Upper.SupplyStock.Finish

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem rapid (hk : 1 ≤ K) (ht : T.Nonempty) (h : Retention G A P T K)
    (hh : Advancer d P n E) (hv : Visits G A a b (bs++us++ds++vs))
    (hn : (bs++us++ds++vs).length ≤ n) (hp : Ledger.Paid T x (moves (bs++us++ds++vs)))
    (hg : Regular T K x (bs++us++ds++vs)) (hc : MassCap T x (bs++us++ds) β)
    (hr : R ⊆ T) (hb : Ceiling R x (bs++us++ds) (mass T x))
    (hf : Future (T \ R) (x+(moves (bs++us++ds)).sum) vs ((E*(n*K+1) : ℕ)*β))
    (hΩ : Greedy.Uses Visit.letter Ω (bs++us++ds++vs))
    (hu : Greedy.Complete Visit.letter Ω T.card us) (hd : Greedy.Full Visit.letter Ω ds) :
    Supplied G A T (pieces d n K L) a x bs us ds vs := by
  obtain ⟨c,hv',hw⟩ := hv.divide
  obtain ⟨e,hb',hd'⟩ := hv'.divide
  have hn₁ : (bs++us).length ≤ n := by simp only [List.length_append] at hn ⊢; omega
  have hn₂ : vs.length ≤ n := by rw [List.length_append] at hn; omega
  have hu₁ : Greedy.Uses Visit.letter Ω (bs++us) :=
    fun _ hi => hΩ _ (List.mem_append_left _ (List.mem_append_left _ hi))
  have hu₂ : Greedy.Uses Visit.letter Ω vs := fun _ hi => hΩ _ (List.mem_append_right _ hi)
  have hx := mass_nonneg (T := T) (x := x) (fun _ hi => hp.start hi)
  rw [moves_append] at hp
  obtain ⟨r₁,r₂,ha,he⟩ := hh T Ω vs us _ hn₂ hu₂ hu hw.coarsens.2
    (paid_coarsen hw.coarsens.1 hp.last)
  have hs {i} (hi : i ∈ T \ R) := hf.supply Finset.sdiff_subset (hc _ (List.prefix_refl _)) he hi
  have hp' := hp.first
  rw [moves_append] at hp'
  obtain ⟨y,hy,_,go⟩ := request_stock G A T R K hk h hr _ _ _ _ _ hb' hp'.first hx hb.left
  obtain ⟨es,r,hv₀,h₀,hp₀,hg₀,hc₀⟩ := go x hy.reduced
  have he₀ : Easy T (pieces d n K L) x es := by
    apply hg₀.easy hp₀ hk (h₀.length.ge.trans hn₁) ht
    intro D hD
    apply (hc₀ _ hD).trans
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((requestCost.mono hn₁).trans (Nat.le_add_left ..))) hx
  have hw₀ (i) (hi : i ∈ T) : 0 ≤ r₁.sum i := by simpa using ha.supply.finish hi
  obtain ⟨t,ht,ht',he'⟩ := h₀.pay hu₁ hd hd' hp'.last hw₀ (fun i hi =>
    h₀.cover hg.left.left hc.left hn₁ (hx.trans hc.entry) (Finset.mem_sdiff.mp hi).1 (hs hi))
  exact finish hb' hv₀ hw h₀ he₀ hp₀ ha ht ht' he'

end Retain
end VASS.Ordinary.Raw.Terminal
