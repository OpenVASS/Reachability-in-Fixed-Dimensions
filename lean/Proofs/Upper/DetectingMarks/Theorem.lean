import Statements.DetectingMarks
import Proofs.Upper.DetectingBlock.Theorem
import Proofs.Upper.LetterBands.Basic

/-! A light full-rank set lies inside the small side of the
opening band. At unmarked positions every such set has enough
stock for the next short fragment. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}

theorem mem_tags : τ ∈ tags V T B Y ↔ Opening V T B τ Y.entry := by
  classical
  simp [tags]

theorem Detects.light (ht : Detects V T) (hb : B.Valid d C L U β)
    (hx : ∀ i ∈ T, 0 ≤ Y.entry i) (hf : β ≤ mass T Y.entry)
    (hr : R ⊆ T) (he : rankOn V R = rankOn V T)
    (hl : mass R Y.entry < B.high (d+1)) :
    (tags V T B Y).Nonempty := by
  obtain ⟨n,hn,S,hs,h₀,h₁,_⟩ := opening_band B T Y.entry [] U β hb hf
    (by rw [travel_nil]; exact (hb.positive _).le)
  have hsub : R ⊆ S := by
    intro i hi
    by_contra h
    exact (lt_of_le_of_lt (le_mass hi (fun j hj => hx j (hr hj))) hl).not_ge
      ((hb.decreasing (show n ≤ d+1 by omega)).trans
        (h₁ i (Finset.mem_sdiff.mpr ⟨hr hi,h⟩)))
  refine ⟨(S,⟨n,by omega⟩,R,mark V Y.entry Y.item),mem_tags.mpr ⟨hs,?_,h₀,h₁⟩⟩
  exact fun _ hu _ hv h => ht.subset hr he _ hu _ hv (fun _ hi => h _ (hsub hi))

theorem piece_floor (hr : R ⊆ T) (hα : 0 ≤ α) (h : ShortPiece T α p)
    (hx : 2*α ≤ mass R x) (hy : α ≤ mass R (x+p.sum)) :
    Ledger.Floor R x p α := by
  intro q hq
  rcases h with ht|⟨v,rfl⟩
  · have h₁ := LetterBands.mass_between (x := x) hr List.nil_prefix hq
    rw [List.sum_nil,add_zero] at h₁
    linarith only [hx,h₁,ht]
  rcases List.prefix_cons_iff.mp hq with rfl|⟨t,rfl,ht⟩
  · rw [List.sum_nil,add_zero]
    linarith only [hα,hx]
  obtain rfl := List.eq_nil_of_prefix_nil ht
  exact hy

theorem join_floor (h : Ledger.Floor T x p β) (g : Ledger.Floor T (x+p.sum) q β) :
    Ledger.Floor T x (p++q) β := by
  intro t ht
  rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append p q) with hp|⟨v,rfl⟩
  · exact h _ hp
  rw [List.sum_append,←add_assoc]
  exact g _ ((List.prefix_append_right_inj p).mp ht)

theorem detecting_marks : DetectingMarks := by
  intro d P C L V T B U β x u Y hb ht w hw hp hf hs ho R hr he
  dsimp only [w] at hw hp hf hs ho
  have hpos := hb.positive (d+1)
  induction u generalizing x with
  | nil =>
    have h₀ : B.high (d+1) ≤ mass R x := by
      rw [←hw.head]
      apply le_of_not_gt
      intro hl
      obtain ⟨τ,hτ⟩ := ht.light hb (Y := Y) (by rw [hw.head];exact fun _ hi => hp.start hi)
        (by rw [hw.head];exact hf.start) hr he hl
      exact Finset.notMem_empty τ (ho Y (by simp) hτ)
    intro t h
    have he : t = [] := List.eq_nil_of_prefix_nil h
    rw [he,List.sum_nil,add_zero]
    linarith only [hpos,h₀]
  | cons Z u ih =>
    have h₀ : B.high (d+1) ≤ mass R x := by
      rw [←hw.head]
      apply le_of_not_gt
      intro hl
      obtain ⟨τ,hτ⟩ := ht.light hb (Y := Z) (by rw [hw.head];exact fun _ hi => hp.start hi)
        (by rw [hw.head];exact hf.start) hr he hl
      exact Finset.notMem_empty τ (ho Z (by simp) hτ)
    simp only [List.cons_append,trail,List.map_cons,moves_cons] at hp hf ⊢
    have h₁ := ih _ hw.tail hp.last hf.last
      (fun _ h => hs _ (List.mem_cons_of_mem _ h)) (fun _ h => ho _ (List.mem_cons_of_mem _ h))
    exact join_floor (piece_floor hr (by positivity) (hs Z (by simp)) (by linarith only [h₀,hpos]) h₁.start) h₁

theorem Segment.divide (h : Segment G A T B U β n a b x (u++v)) :
    ∃ i, Segment G A T B U β n a i x u ∧
      Segment G A T B U β n i b (x+(moves (trail u)).sum) v := by
  obtain ⟨hv,hp,hb,hr,he,hf,hu,ht,hs⟩ := h
  simp only [trail,List.map_append,moves_append] at hv hp hb he hf hu ht
  obtain ⟨i,h₁,h₂⟩ := hv.divide
  obtain ⟨p₁,p₂⟩ := hp.divide
  obtain ⟨b₁,b₂⟩ := hb.split
  refine ⟨i,⟨h₁,p₁,b₁,hr.split.1,he.first,first_floor hf,(split_roof hu).1,
    first_travel ht,fun _ h => hs _ (List.mem_append_left _ h)⟩,
    h₂,p₂,b₂,hr.split.2,he.last,hf.last,(split_roof hu).2,last_travel ht,
    fun _ h => hs _ (List.mem_append_right _ h)⟩

theorem opening (h : Begins (tags V T B) τ w) (hr : Recorded x w) :
    Opening V T B τ x := by
  obtain ⟨Y,t,rfl,hh⟩ := h
  rw [←hr.head]
  exact mem_tags.mp hh

theorem detecting_groups : DetectingGroups := by
  obtain ⟨c,hblock⟩ := detecting_block
  refine ⟨c,?_⟩
  intro d P n W a b G A H T x B U β τ gs hs Y t Λ V us w hdata hreg hm hu hb
  obtain ⟨K,hK,hret,hB⟩ := hdata.prices
  have he : (gs++us).flatten = w := by simp [us,w]
  obtain ⟨F,E,ts,es,vs,Ω,hf,h₀,_,_,h₃,hw,hcom,hfull,hrep⟩ :=
    repeated_groups B _ τ gs us Λ x (Finset.card_pos.mpr hdata.nonempty) hm hu hb
      (by rw [he];exact hreg.recorded)
  have hY : Y = F := (List.cons.inj hf).1
  subst F
  rw [he] at h₀ hw
  have hx := opening h₀ hreg.recorded
  let ys := trail gs.flatten ++ trail (Y::ts) ++ trail (E::es)
  have hew : w = gs.flatten++(Y::ts)++(E::es)++vs := by
    rw [← he,List.flatten_append,hf]
    simp
  have hew' : trail w = ys ++ trail vs := by simp only [hew,ys,trail,List.map_append]
  have hr' := hreg.recorded
  rw [hew] at hr'
  have hv := hreg.visits
  have hpo := hreg.pools
  have hl := hreg.blocks
  have hp := hreg.paid
  have hroof := hreg.roof
  rw [hew'] at hv hpo hl hp hroof hw
  have hl' : Opening V T B τ (x+(moves ys).sum) := by
    apply opening h₃
    simpa only [ys,trail,List.map_append] using hr'.split.2
  have hr : mass T (x+(moves ys).sum) ≤ U := by
    rw [moves_append] at hroof
    simpa using (split_roof hroof).2 [] List.nil_prefix
  refine ⟨hx.smaller,hx.detects,?_⟩
  rw [hew']
  apply hblock (n := n) (ℓ := τ.2.1) G A H B T τ.1 x (trail gs.flatten) (trail ts)
    (trail es) (trail vs) Y.item E.item Ω U β
    hdata.space hK (hret _) hv hpo hl hw hdata.nonempty hcom hfull hp
    hx.smaller.1 hx.detects hB hx.low hl'.low _ hrep
  intro i hi
  rw [moves_append] at hp
  exact ⟨hx.high i hi,hl'.high i hi,
    (le_mass (Finset.mem_sdiff.mp hi).1 (fun _ hj => hp.last.start hj)).trans hr⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
