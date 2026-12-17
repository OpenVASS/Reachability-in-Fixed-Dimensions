import Proofs.Upper.VisitRule.Theorem
import Proofs.Upper.Line.Scalar

/-! Keep every required arc on a short walk before inserting cycles.
At a cut assign each remaining requirement to only one side.
This gives a quadratic bound even after storing a large reading. -/

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

def weight (i : Fin d) (c : List (Arc d)) := effect c i

theorem sum_effect (i : Fin d) (cs : List (List (Arc d))) :
    effect cs.flatten i = (cs.map (weight i)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => rw [List.flatten_cons,effect_append,ih,List.map_cons,List.sum_cons];rfl

theorem track_all (hw : Walk G p w q) (hl : G.length ≤ L) (R : List (Arc d)) :
    ∃ (u : List (Arc d)) (cs : List (List (Arc d))), Walk G p u q ∧ u.length+1 ≤ (R.length+1)*(L+1) ∧
      (∀ e ∈ R, e ∈ w → e ∈ u) ∧ (∀ c ∈ cs, SimpleCycle G c ∧ c ⊆ w) ∧
      ∀ i, effect w i = effect u i + (cs.map (weight i)).sum := by
  generalize hR : R.length = n
  induction n using Nat.strong_induction_on generalizing R p w q
  rename_i n ih
  subst n
  cases R with
  | nil =>
    obtain ⟨u,cs,hu,hn,hc,hp⟩ := cycle_erasure G w _ _ hw
    refine ⟨u,cs,hu,?_,by simp,fun c he => ⟨hc _ he,fun _ h =>
      hp.symm.subset (List.mem_append_right _ (List.mem_flatten.mpr ⟨c,he,h⟩))⟩,?_⟩
    · simpa using Nat.succ_le_succ ((hu.length_le hn.of_append_left).trans hl)
    · intro i;rw [effect_perm hp,effect_append,sum_effect]
  | cons a R =>
    rw [List.length_cons] at ih ⊢
    by_cases ha : a ∈ w
    · obtain ⟨u,v,rfl,hu,hv⟩ := hw.at_source ha
      let f := fun e : Arc d => decide (e ∈ u)
      let A := R.filter f
      let D := R.filter fun e => !f e
      have hlen : R.length = A.length+D.length := List.length_eq_length_filter_add f
      obtain ⟨u',cs,h₁,h₂,h₃,h₄,h₅⟩ := ih A.length (by omega) hu A rfl
      obtain ⟨v',ds,g₁,g₂,g₃,g₄,g₅⟩ := ih D.length (by omega) hv D rfl
      refine ⟨u' ++ a::v',cs++ds,h₁.append (.cons (hw.subset ha) g₁),?_,?_,?_,?_⟩
      · have hsum := Nat.add_le_add h₂ g₂
        rw [← add_mul,show A.length+1+(D.length+1) = R.length+1+1 by omega] at hsum
        rw [List.length_append,List.length_cons];omega
      · intro e he hx
        simp only [List.mem_append,List.mem_cons] at he hx ⊢
        rcases he with rfl|he
        · exact .inr (.inl rfl)
        by_cases hu : e ∈ u
        · exact .inl (h₃ _ (List.mem_filter.mpr ⟨he,by simp [f,hu]⟩) hu)
        rcases hx.resolve_left hu with rfl|h
        · exact .inr (.inl rfl)
        · exact .inr (.inr (g₃ _ (List.mem_filter.mpr ⟨he,by simp [f,hu]⟩) h))
      · intro c he
        rcases List.mem_append.mp he with h|h
        · exact ⟨(h₄ _ h).1,fun _ e => List.mem_append_left _ ((h₄ _ h).2 e)⟩
        · exact ⟨(g₄ _ h).1,fun _ e =>
            List.mem_append_right _ (List.mem_cons_of_mem _ ((g₄ _ h).2 e))⟩
      · intro i
        rw [effect_append,effect_cons,effect_append,effect_cons,List.map_append,
          List.sum_append,h₅,g₅]
        omega
    · obtain ⟨u,cs,hu,hl,he,hg,hm⟩ := ih R.length (Nat.lt_succ_self _) hw R rfl
      refine ⟨u,cs,hu,hl.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_,hg,hm⟩
      intro e hh hx
      rcases List.mem_cons.mp hh with rfl|hh
      · exact False.elim (ha hx)
      · exact he _ hh hx

theorem track (hw : Walk G p w q) (hl : G.length ≤ L) (i : Fin d) (R : List (Arc d)) :
    ∃ (u : List (Arc d)) (cs : List (List (Arc d))), Walk G p u q ∧ u.length+1 ≤ (R.length+1)*(L+1) ∧
      (∀ e ∈ R, e ∈ w → e ∈ u) ∧ (∀ c ∈ cs, SimpleCycle G c ∧ c ⊆ w) ∧
      effect w i = effect u i + (cs.map (weight i)).sum := by
  obtain ⟨u,cs,hu,hl,he,hg,hm⟩ := track_all hw hl R
  exact ⟨u,cs,hu,hl,he,hg,hm i⟩

end VASS.Ordinary.Raw.Line
