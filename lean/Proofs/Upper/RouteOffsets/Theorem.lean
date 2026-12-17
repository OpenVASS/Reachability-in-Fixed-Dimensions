import Statements.RouteOffsets
import Proofs.Upper.Potential.Paths

/-! A graph covered by a walk has compatible control potentials.
Use the supplied floors on the path to each reachable control. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d p q r L M : ℕ} {G w u v : List (Arc d)} {x y : Config d}

namespace Private

theorem Covered.related (hc : Covered G p) (hu : Walk G p u q) (hv : Walk G p v q) :
    Line.Related G u v := by
  obtain ⟨w,r,hw,hs⟩ := hc
  have ht {a b l} (h : Walk G a l b) (ha : a ∈ w.map Arc.src ++ [r]) :
      b ∈ w.map Arc.src ++ [r] := by
    induction h with
    | nil => exact ha
    | @cons e u q he _ ih =>
      apply ih
      obtain ⟨l,m,eq,_,hm⟩ := hw.at_source (hs he)
      rw [eq,List.map_append,List.append_assoc,List.map_cons,List.cons_append]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hm.start)
  have hq := ht hu hw.start
  obtain ⟨a,b,he,ha,_⟩ := hw.endpoint hq
  have hh {l} (hl : Walk G p l q) : Line.Related G l a :=
    Line.travel hw ha he hs hl (.nil _) (g := w) rfl
  exact (hh hu).trans (hh hv).symm

theorem Covered.offsets (hc : Covered G x.pc)
    (hf : ∀ i, (∀ v ∈ cycleSpace G, v i = 0) → Floor G x i) (hb : BoundUpdates G M) :
    ∃ c, Offsets G x c (G.length*M) := by
  choose t hl he ht hn using Offsets.path G x.pc
  obtain ⟨w,q,hw,hs⟩ := show Covered G x.pc from hc
  have hz : effect (t x.pc) = 0 := by ext;simp [he _ rfl]
  refine ⟨fun p => effect (t p),hz,?_,?_,?_⟩
  · intro q i
    by_cases h : ReachControl G x.pc q
    · exact (effect_bound (ht q h).subset i M (fun a ha => hb a ha i)).trans
        (Nat.mul_le_mul_right _ (hl q))
    · simp [hn q h]
  · intro e ha
    obtain ⟨u,_,_,hu,_⟩ := hw.at_source (hs ha)
    have h₁ := (ht e.src ⟨_,hu⟩).append (.single ha)
    have hr := (hc.related h₁ (ht e.dst ⟨_,h₁⟩)).mem
    have eq : liftRow (effect (t e.src ++ [e])) = liftRow (effect (t e.src)) + liftRow e.change := by
      funext i
      simp [liftRow,effect_append]
    rwa [eq] at hr
  · intro J hj q i hi
    simp only [hz,Pi.zero_apply,sub_zero]
    by_cases h : ReachControl G x.pc q
    · exact hf i (fun _ h => hj _ h i hi) q (t q) (ht q h)
    · simp [hn q h]

end Private

theorem route_offsets : RouteOffsets := by
  intro d L F hl hv hw hc hf
  exact ⟨hl,hv,hw,.inr (fun _ hb => hc.offsets hf hb)⟩

end VASS.Ordinary.Raw.Terminal.Outer
