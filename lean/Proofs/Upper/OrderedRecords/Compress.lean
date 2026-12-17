import Proofs.Upper.OrderedRecords.Relations

/-! A prefix relation can shrink strictly only as many times as there
are pairs of boundary states. Each retained child can itself be replaced
by a short sublist with the same boundary relation. -/

namespace VASS.Linear.Records

open Finset
open scoped Classical

variable {V : Type} {l w a n d r t u k c b : ℕ} {X : Records V l}
    {P Q : Finset V} {s z y g : Finset ℕ} {f : ℕ → V → Fin (l+1)} {m : ℕ → ℝ}

noncomputable def score (X : Records V l) (P : Finset V) (s : Finset ℕ) :=
  (X.rel P s).toFinset.card

theorem score_le (X : Records V l) (P : Finset V) (s : Finset ℕ) :
    X.score P s ≤ (l+1)^(2*P.card) := by
  classical
  unfold score
  refine card_le_univ _ |>.trans ?_
  simp [Fintype.card_prod,two_mul,pow_add]

theorem strict_score (h : X.rel P z ≠ X.rel P s) (hz : z ⊆ s) :
    X.score P s < X.score P z :=
  card_lt_card (Set.toFinset_ssubset_toFinset.mpr
    (Set.ssubset_iff_subset_ne.mpr ⟨X.rel_mono P hz,Ne.symm h⟩))

def Compact (X : Records V l) (P : Finset V) (s : Finset ℕ) (n : ℕ) :=
  ∃ z ⊆ s, X.rel P z = X.rel P s ∧ z.card ≤ n

theorem Compact.project (h : X.Compact Q s n) (hp : P ⊆ Q) : X.Compact P s n := by
  obtain ⟨z,hz,e,hc⟩ := h
  exact ⟨z,hz,project_eq hp e,hc⟩

theorem Compact.increase (h : X.Compact P s n) (hk : n ≤ k) : X.Compact P s k := by
  obtain ⟨z,hz,e,hc⟩ := h
  exact ⟨z,hz,e,hc.trans hk⟩

theorem combine_aux (G : ℕ → Finset ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → X.Separated P (G i) (G j))
    (hs : ∀ i ∈ s, X.Compact P (G i) n) :
    X.Compact P (s.biUnion G) (((l+1)^(2*P.card) - X.score P (s.biUnion G)) * n) := by
  induction s using induction_on_max with
  | h0 =>
    rw [biUnion_empty]
    exact ⟨∅,Subset.rfl,rfl,by simp⟩
  | step i s hi ih =>
    rw [biUnion_insert,union_comm]
    have sep : X.Separated P (s.biUnion G) (G i) := by
      have e : ∀ j ∈ s, X.Separated P (G j) (G i) :=
        fun j hj => h j (mem_insert_of_mem hj) i (mem_insert_self ..) (hi j hj)
      constructor
      · intro t ht
        obtain ⟨j,hj,ht⟩ := mem_biUnion.mp ht
        exact (e j hj).earlier t ht
      · intro t ht
        obtain ⟨j,hj,ht⟩ := mem_biUnion.mp ht
        exact (e j hj).shared t ht
    obtain ⟨y,hy,ey,cy⟩ := ih
      (fun j hj k hk => h _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))
      (fun j hj => hs _ (mem_insert_of_mem hj))
    by_cases he : X.rel P (s.biUnion G) = X.rel P (s.biUnion G ∪ G i)
    · refine ⟨y,hy.trans subset_union_left,ey.trans he,?_⟩
      simpa only [score,he] using cy
    · obtain ⟨z,hz,ez,cz⟩ := hs i (mem_insert_self ..)
      refine ⟨y ∪ z,union_subset_union hy hz,sep.replace (sep.sub hy hz) ey ez,?_⟩
      have ht := strict_score he subset_union_left
      have := score_le X P (s.biUnion G)
      refine (card_union_le _ _).trans ((Nat.add_le_add cy cz).trans ?_)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)

theorem combine (G : ℕ → Finset ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → X.Separated P (G i) (G j))
    (hs : ∀ i ∈ s, X.Compact P (G i) n) (hc : P.card ≤ d) :
    X.Compact P (s.biUnion G) ((1+(l+1)^(2*d))*n) := by
  refine (combine_aux G s h hs).increase (Nat.mul_le_mul_right _ ?_)
  exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by omega : 0 < l+1)
    (Nat.mul_le_mul_left 2 hc)).trans (Nat.le_add_left ..))

theorem leaf (hw : ∀ t ∈ s, X.active t ⊆ P) (hc : P.card ≤ d) :
    X.Compact P s ((1+(l+1)^(2*d))^(0+1)) := by
  have h : ∀ i ∈ s, ∀ j ∈ s, i < j → X.Separated P {i} {j} := by
    intro i hi j _ hij
    constructor
    · simpa using hij
    · simp only [mem_singleton,forall_eq]
      exact fun v hv _ => hw i hi hv
  have hs : ∀ i ∈ s, X.Compact P {i} 1 :=
    fun i _ => ⟨{i},Subset.rfl,rfl,by simp⟩
  simpa using combine (fun i => {i}) s h hs hc

end VASS.Linear.Records
