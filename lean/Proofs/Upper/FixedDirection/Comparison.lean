import Proofs.Upper.FixedDirection.Cuts

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


theorem debit_safe (h : Before x (encode k s ++ [debit n j]) i H) :
    ¬Reaches x (bare s) i H ∧ x i + effect (encode k s ++ [debit n j]) i < H := by
  have ht := h _ (debit n j) [] rfl
  refine ⟨fun hm => h.left.no_hit ht (reaches_iff.mpr hm),?_⟩
  simp only [effect_append,effect_cons,effect_nil,debit,Check.bill,Pi.neg_apply]
  omega

theorem reference (h : Reference G p q S I x b s H) :
    Relaxed (graph G (marks s).length (checklist s)) (port 0 p) (port (marks s).length q)
      S I x b (encode 0 s) H := by
  refine ⟨original_walk h.route,h.old.inside,fun i hi => reaches_iff.mpr (h.old.hits _ hi),
    ?_,?_⟩
  · intro u v e i hi hb
    rcases cut e with ⟨o,t,n,rfl,rfl,rfl⟩ | ⟨o,t,n,j,rfl,rfl,rfl⟩
    · rw [encode_effect]
      exact h.old.legal _ _ (bare_append ..) i hi (bare_before hb)
    · have ht := h.checks o j t rfl i hi (debit_safe hb).1
      rw [effect_append,encode_effect,effect_cons,effect_nil]
      simp only [debit,Pi.neg_apply]
      omega
  · intro i hi hm
    rw [encode_effect]
    exact h.old.small _ hi fun he => hm (reaches_iff.mpr he)

theorem checklist_bound (h : ∀ j ∈ marks s, ∀ i, j.amount i ≤ N) :
    ∀ k < (marks s).length, ∀ i, (checklist s k).amount i ≤ N := by
  intro k hk
  rw [checklist,List.getElem?_eq_getElem hk,Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem tagged (he : encode k s = u ++ a::v) (ha : tag a = true) :
    ∃ o j t n, s = o ++ .stop j::t ∧ u = encode k o ∧ a = debit n j := by
  rcases cut he with ⟨o,t,n,rfl,rfl,ht⟩ | ⟨o,t,n,j,rfl,rfl,ht⟩
  · cases t with
    | nil => contradiction
    | cons b t =>
      cases b with
      | edge b =>
        rw [encode] at ht
        rw [(List.cons.inj ht).1,tag_copy] at ha
        contradiction
      | stop j =>
        rw [encode] at ht
        exact ⟨o,j,t,n,rfl,rfl,(List.cons.inj ht).1⟩
  · rw [(List.cons.inj ht).1,tag_refund] at ha
    contradiction

end VASS.Ordinary.Travel.Layer
