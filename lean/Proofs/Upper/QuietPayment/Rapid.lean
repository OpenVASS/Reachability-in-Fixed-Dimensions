import Statements.QuietPayment
import Proofs.Upper.PaidAlphabet.Supply

/-! A rapid increase admits the same supply and settlement as in the ordinary
omission argument. Here the prefix keeps the quantitative variation bound
and the original regularity at all interior cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem Quiet.left (h : Quiet T n K L x (cs++ds)) : Quiet T n K L x cs :=
  ⟨h.1.left,fun V hv => h.2 V (List.mem_append_left _ hv)⟩

theorem Quiet.settle (hv : Visits G A a b (bs++us)) (hv' : Visits G A a b es)
    (hw : Visits G A c e vs)
    (h : Changes R (bs++us) es r) (hs : Quiet T n K L x es) (hp : Ledger.Paid T x (moves es))
    (ha : Advance Visit.letter Letter.generates T 0
      (x+(moves (bs++us++ds)).sum) vs us (pooled vs) r₁ r₂)
    (ht : Assigned Visit.letter Letter.generates ds t)
    (ht' : Ledger.Paid T (x+(moves es).sum+r₁.sum) t) (he : Preserves (r++moves ds) t) :
    Alphabet.SupplyFor G A T (Quiet T n K L) a x bs us ds vs := by
  obtain ⟨fs,gs,j,rfl,hb,hf,hg,hf',hg'⟩ := align h.fixed hv hv'
  have hc : Coarsens (moves (fs++gs)) (moves fs ++ pooled gs) := by
    rw [moves_append]
    exact (Coarsens.refl _).append hg.coarsens.1
  have h₁ : Assigned Visit.letter Letter.generates gs (pooled gs) := hg.coarsens.2
  obtain ⟨m,hm,ha'⟩ := (same_letters hg' h₁).add ha.early
  have hl : fs.length = bs.length := by simpa using congrArg List.length hf'
  have ht₀ : List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) bs fs := by
    have ht₀ := List.forall₂_take bs.length h.fixed
    rw [List.take_left,← hl,List.take_left] at ht₀
    exact ht₀
  refine ⟨fs,_,_,hf,hb,hl,hf',ht₀,hs.left,(ha'.append ht).append ha.late,?_⟩
  have ht'' := ht'
  rw [← hc.total] at ht''
  have hp' := h.transfer he
  rw [← moves_append] at hp'
  rw [moves_append (bs++us++ds)]
  exact Retain.combine (paid_coarsen hc hp) ha.supply ht''
    (hp'.trans (hc.preserves.append (.refl _))) ha.tail
    (hw.coarsens.1.preserves.trans ha.preserve) hm

theorem Quiet.rapid (hk : 1 ≤ K) (h : Retention G A P T K)
    (hh : Advancer d P n E) (hv : Visits G A a b (bs++us++ds++vs))
    (hn : (bs++us++ds++vs).length ≤ n) (hp : Ledger.Paid T x (moves (bs++us++ds++vs)))
    (hg : Regular T K x (bs++us++ds++vs)) (hc : MassCap T x (bs++us++ds) β)
    (hr : R ⊆ T) (hb : Ceiling R x (bs++us++ds) (mass T x))
    (hf : Future (T \ R) (x+(moves (bs++us++ds)).sum) vs ((E*(n*K+1) : ℕ)*β))
    (hΩ : Greedy.Uses Visit.letter Ω (bs++us++ds++vs))
    (hu : Greedy.Complete Visit.letter Ω T.card us) (hd : Greedy.Full Visit.letter Ω ds) :
    Alphabet.SupplyFor G A T (Quiet T n K L) a x bs us ds vs := by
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
  have he₀ : Quiet T n K L x es := by
    refine ⟨hg₀,?_⟩
    intro D hD
    apply (hc₀ _ hD).trans
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((requestCost.mono hn₁).trans (Nat.le_add_left ..))) hx
  have hw₀ (i) (hi : i ∈ T) : 0 ≤ r₁.sum i := by simpa using ha.supply.finish hi
  obtain ⟨t,ht,ht',he'⟩ := h₀.pay hu₁ hd hd' hp'.last hw₀ (fun i hi =>
    h₀.cover hg.left.left hc.left hn₁ (hx.trans hc.entry) (Finset.mem_sdiff.mp hi).1 (hs hi))
  exact Quiet.settle hb' hv₀ hw h₀ he₀ hp₀ ha ht ht' he'

end VASS.Ordinary.Raw.Terminal.Outer
