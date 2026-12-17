import Proofs.Upper.ReadingBlock.Rules

/-! A mixed residual with no admissible position is the sole additional payment needed by the rank-three selection on a word of bounded travel. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem block_request : ∃ z c l u v w, ∀ {d P L M K e a b : ℕ} (G : List (Arc d))
    (C : Chunk d) (H : Space d) (T : Finset (Fin d)) (μ R : ℕ → ℕ) (p q : ℕ)
    (x : Stock d) (cs : List (Visit d P)) (A : ℝ) (ν : ℕ → ℕ),
    let n := 2*(L+1)
    let D := sectionWidth d P L M K z c l
    let k := testCost d 0 (Fintype.card (Letter d P))
    cycleSpace G ≤ H → SmallSpace H L → rankOn (silentSpace H C.waiting) T = 3 →
    (∃ v ∈ silentSpace H C.waiting, Available T v) → 1 ≤ K →
    (∀ B, PhysicalRetention G C P B K) → VisitTest G C P μ → Monotone R →
    (∀ v, G.length ≤ μ v) → (∀ v, BoundUpdates G (μ v)) →
    (∀ v, pieces d n K (ratio w d P n K)*(4*d+2) ≤ μ v) →
    (∀ i, plainCost u v d L M D ≤ μ i) →
    (∀ v, 2*μ v ≤ ν v) → k ≤ e →
    (∀ A' : ℝ, 0 ≤ A' → ∀ j, p ≤ j → j ≤ q →
      OnUnplaced P G C H T L M A' (A'/D) μ R p j e) →
    Visits G C a b cs → PoolsAt G C cs → cs.length ≤ L+1 → x ∈ silentSpace H C.waiting →
    Ledger.Paid T x (moves cs) → 0 ≤ A → Ledger.Floor T x (moves cs) A →
    travel T (moves cs) ≤ M*A → Ask G C T x a b cs ν R p q (readingCount d P (T.card-1) e) := by
  obtain ⟨z,c,l,hscale⟩ := trial_scale
  obtain ⟨u,v,hplain⟩ := plain_request
  obtain ⟨w,hsm⟩ := small_request
  refine ⟨z,c,l,u,v,w,?_⟩
  intro d P L M K e a b G C H T μ R p q x cs A ν n D k hg hs hr hv hk hret test hm hl hu
    hfee hplainfee hν hke solve hcs hpool hn hx hp ha hf ht
  have hD : 1 ≤ D := (hscale (M:=M) G C H T A hg hs hk hret ha).1
  obtain ⟨A',ha',ds,hd,hp',ho,hle,hpd,hy⟩ :=
    face_cut G C H T x cs A hD hg hcs hpool hn hx hp ha hf ht
  obtain ⟨_,s,hs',he,ht'⟩ := hscale (M:=M) G C H T A' hg hs hk hret ha'
  have small := hsm (L:=L) G C H T μ R p q hg hv hk hret test hm hl hu hfee
  have small' : SmallRequest P G C H T L μ R p q e := by
    intro i hi hi' S hS hr' a b y us h₁ h₂ h₃ h₄
    exact (small i hi hi' S hS hr' a b y us h₁ h₂ h₃ h₄).raise hke
  have h' := ht'.select hs' he hg hr test hm small'
    (fun i j y ts => hplain G C H T y ts A' μ R hD hg hs hr hv hl hu hplainfee)
    (solve A' ha') hd hy hp' hpd
  exact h'.recover ho hle hν

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
