import Statements.HeadSeries
import Proofs.Upper.RankSchedule.Head
import Proofs.Upper.RankStep.Change

/-! Use the common terminal bound K as the threshold on both ends.
The fixed proposal has size s even when the selected stocks reach K.
Its complement contains no site of value at most K. -/

namespace VASS.Ordinary.Raw.Terminal.Head

open Linear

noncomputable section

variable {d L s K V n : ℕ} {F : Journey d}

def cost (b L s K : ℕ) :=
  K + L*Store.width s + elementary b (entry L + (s+(K+1)*s+(K+K)))

def small (x : Stocking d) (K : ℕ) := Finset.univ.filter fun j => x j ≤ K

theorem small_limit (x : Stocking d) (K : ℕ) (i : Fin d) (h : i ∈ small x K) :
    x i ≤ K := (Finset.mem_filter.mp h).2

theorem large {x : Stocking d} {i : Fin d} (h : i ∈ Finset.univ \ small x K) :
    K < x i := by
  apply lt_of_not_ge
  intro g
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)

theorem Into.mono (h : Into F L K) (hv : K ≤ V) : Into F L V := by
  obtain ⟨Z,H,t,hz,hZ,rest⟩ := h
  exact ⟨Z,H,t,hz,hZ.enlarge hv,rest⟩

structure Offer (F : Journey d) (L s K V : ℕ) (I : Panel d 1 n) : Prop where
  first : First F Finset.univ (small F.start.stock K) (small F.finish.stock K) s I
  charge : ∀ M R m f, I.Reported (History.one F) M R 0 m f →
    s ≤ M → Lineup.priceLimit M ≤ K →
    (∀ u ≤ 2^M, Panel.boxSize d 1 M R 0 u ≤ K) → Into F L V

theorem Offer.large_at {I : Panel d 1 n} (h : Offer F L s K V I)
    (b : Bool) (i : Fin d) (hi : i ∈ I.marks b) : K < I.stock b i := by
  cases b
  · rw [h.first.left] at hi
    simpa only [Panel.stock,Panel.left,Bool.false_eq_true,if_false,h.first.old] using large hi
  · rw [h.first.right] at hi
    simpa only [Panel.stock,Panel.right,if_true,h.first.old] using large hi

theorem offers : ∃ a b, ∀ {d : ℕ} (F : Journey d) (L K : ℕ),
    d ≤ L → Chain.Ready L (.visit F) → cycleRank F.graph = d →
    let s := elementary a L
    let V := cost b L s K
    Changed F L V ∨ ∃ n, ∃ I : Panel d 1 n, Offer F L s K V I := by
  obtain ⟨a,b,ha⟩ := head_progress
  refine ⟨a,b,?_⟩
  intro d F L K hd hr h s V
  have h₀ : L ≤ s := (Nat.le_add_right ..).trans (elementary_ge _ _)
  have h₁ : L*Store.width s ≤ V := by unfold V cost; omega
  have h₂ : elementary b (entry L + (s+(K+1)*s+(K+K))) ≤ V :=
    Nat.le_add_left ..
  rcases ha F L hd hr h with ⟨t,ht,hp,hz,hl⟩ | hf
  · exact .inl (.inl ⟨t,ht.mono h₁,hp,hz,
      hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _)⟩)
  rcases hf _ _ K (small_limit _ _) (small_limit _ _) with hi | ⟨n,I,hi,hg⟩
  · change Into F L (elementary b (entry L + (s+(K+1)*s))) at hi
    exact .inl (.inr (hi.mono ((elementary_mono b (by omega)).trans h₂)))
  refine .inr ⟨n,I,hi,?_⟩
  intro M R m f he hm hp hb
  have hl : F.graph.length ≤ 2^M := hr.1.trans ((h₀.trans hm).trans Nat.lt_two_pow_self.le)
  have hw : box d F.graph.length M R ≤ K+K := Nat.add_le_add hp (hb _ hl)
  apply (hg M R m f he).mono
  exact (elementary_mono b (by omega)).trans h₂

end
end VASS.Ordinary.Raw.Terminal.Head
