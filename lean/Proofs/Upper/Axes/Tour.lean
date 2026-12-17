import Statements.Rounding
import Statements.Axes
import Proofs.Upper.Access.Cycles
import Proofs.Upper.Box.Weights

/-! A single bounded excursion per listed edge gives a fixed tour
through all possible cycle bases. Its displacement can be debited
before asking for an inventory of corrections. -/

namespace VASS.Ordinary

variable {d : ℕ} {A : Instance d} {p : ℕ} {G w : List (Arc d)}

namespace Tour

def size (s : ℕ) := s*(2*s+1)

theorem size_mono : Monotone size :=
  fun _ _ h => Nat.mul_le_mul h (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))

theorem through (h : A.stronglyConnected) (hp : A.control p)
    (H : List (Arc d)) (hs : H ⊆ A.graph) :
    ∃ w, Walk A.graph p w p ∧ H ⊆ w ∧ w.length ≤ H.length*(2*A.graph.length+1) := by
  induction H with
  | nil => exact ⟨[],.nil _,List.Subset.refl _,Nat.zero_le _⟩
  | cons a H ih =>
    obtain ⟨ha,hs⟩ := List.cons_subset.mp hs
    have h₁ : A.control a.src := Or.inr (Or.inr ⟨a,ha,Or.inl rfl⟩)
    have h₂ : A.control a.dst := Or.inr (Or.inr ⟨a,ha,Or.inr rfl⟩)
    obtain ⟨u,hu,hu'⟩ := (Instance.traffic h hp h₁).simple
    obtain ⟨v,hv,hv'⟩ := (Instance.traffic h h₂ hp).simple
    obtain ⟨w,hw,he,hl⟩ := ih hs
    refine ⟨_,hu.append (.cons ha (hv.append hw)),List.cons_subset.mpr ⟨?_,?_⟩,?_⟩
    · exact List.mem_append_right _ List.mem_cons_self
    · intro b hb
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (he hb)))
    · rw [List.length_append,List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega

theorem exists_short (h : A.stronglyConnected) (hp : A.control p) :
    ∃ w, Tour A.graph p w ∧ w.length ≤ size A.size := by
  obtain ⟨w,hw,he,hl⟩ := through h hp A.graph (List.Subset.refl _)
  exact ⟨w,⟨hw,he⟩,hl.trans (size_mono A.count_le)⟩

theorem copy (h : Tour G p w) {n : ℕ} (hn : 0 < n) : Tour G p (copies w n) := by
  refine ⟨h.1.copies n,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [copies_succ]
  exact fun _ ha => List.mem_append_left _ (h.2 ha)

theorem edge_bound (h : Tour A.graph p w) (hs : w.length ≤ size A.size) (i : Fin d) :
    (effect w i).natAbs ≤ size A.size * 2^A.size :=
  (effect_bound h.1.subset i _ (fun _ e => (A.change_lt e i).le)).trans
    (Nat.mul_le_mul_right _ hs)

end Tour
end VASS.Ordinary
