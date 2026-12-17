import Proofs.Upper.FixedDirection.Comparison

/-! Include a second, temporary test of the stock immediately before
the action. Its loss after a first hit is at most the largest check,
since each test refunds its debit before the action itself starts. -/

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


def padded (f : Check d → List (Arc d)) (j : Check d) :=
  debit 0 j :: refund 0 j :: f j

def offer (f : Check d → List (Arc d)) (a : Arc d) := padded f (readCheck a)

theorem checked (h : Legal S x w) (he : ∀ i ∈ S, j.bill i ≤ x i) :
    Legal S x (debit k j::refund k j::w) := by
  apply legal_cons h.start
  apply legal_cons
  · intro i hi
    simp only [Pi.add_apply,debit,Pi.neg_apply]
    have := he i hi
    omega
  · apply h.increase
    intro i _
    simp [debit,refund]

theorem padded_effect (f : Check d → List (Arc d)) (j : Check d) :
    effect (padded f j) = effect (f j) := by
  funext i
  simp [padded,debit,refund]

theorem padding (l : List (Check d)) (h : Legal S x (l.flatMap f))
    (hb : ∀ j ∈ l, ∀ i, j.amount i ≤ N)
    (he : ∀ i ∈ S, x i + N ≤ y i) : Legal S y (l.flatMap (padded f)) := by
  induction l generalizing x y with
  | nil =>
    exact h.increase (fun i hi => by have := he i hi;omega)
  | cons j l ih =>
    rw [List.flatMap_cons] at h ⊢
    rw [padded,List.cons_append,List.cons_append]
    obtain ⟨hl,ht⟩ := legal_cut h
    apply checked
    · apply Legal.append (hl.increase (y := y) fun i hi => by have := he i hi;omega)
      apply ih ht (fun _ hm => hb _ (List.mem_cons_of_mem _ hm))
      intro i hi
      rw [Pi.add_apply,Pi.add_apply]
      have := he i hi
      omega
    · intro i hi
      have := hl.start i hi
      have := hb j List.mem_cons_self i
      have := he i hi
      unfold Check.bill
      omega

theorem offered (f : Check d → List (Arc d)) (k : ℕ) (s : List (Event d)) :
    insertions tag (offer f) (encode k s) = (marks s).flatMap (padded f) := by
  rw [insertions,← filtered k s,List.flatMap_map]
  rfl

theorem admissible (h : Admits S x s H Q f) (hb : ∀ j ∈ marks s, ∀ i, j.amount i ≤ N) :
    Allowed tag (offer f) S x (encode k s) H (Q+N) := by
  constructor
  · intro u a v he ha i hi hn
    obtain ⟨o,j,t,n,rfl,rfl,rfl⟩ := tagged he ha
    obtain ⟨hz,hl⟩ := h.early o j t rfl i hi fun ht => hn (reaches_iff.mpr ht)
    unfold Funded offer
    rw [read_debit,padded_effect]
    refine ⟨hz,?_⟩
    rw [debit,neg_neg]
    exact checked hl (fun _ _ => le_rfl)
  · intro u v e i hi hu he
    rcases cut e with ⟨o,t,n,rfl,rfl,rfl⟩ | ⟨o,t,n,j,rfl,rfl,rfl⟩
    · rw [encode_effect] at he
      have ht := h.late o t rfl i hi (prior_of_before hu) he
      rw [offered]
      apply padding (N := N) _ ht
      · intro j hj
        exact hb j (by rw [marks_append];exact List.mem_append_right _ hj)
      · intro _ _;simp
    · exact ((debit_safe hu).2.not_ge he).elim

end VASS.Ordinary.Travel.Layer
