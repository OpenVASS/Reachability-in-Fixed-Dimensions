import Statements.Potential
import Proofs.Upper.LineBound.Support
import Proofs.Upper.Annihilator.Space
import Proofs.Upper.GroupProduct.Levels

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Journey

variable {d l r p q L M E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}


namespace Offsets

theorem relate (hw : Run G x w y) (hs : G ⊆ w)
    (hu : Walk G x.pc u q) (hv : Walk G x.pc v q) :
    Line.Related G u v := by
  obtain ⟨a,b,z,he,ha,rfl⟩ := visited hw hs ⟨_,hu⟩
  have hr {t} (ht : Walk G x.pc t z.pc) : Line.Related G t a :=
    Line.travel hw.walk ha.walk he hs ht (.nil _) (g := w) rfl
  exact (hr hu).trans (hr hv).symm

theorem path (G : List (Arc d)) (p q : ℕ) :
    ∃ u : List (Arc d), u.length ≤ G.length ∧ (p = q → u = []) ∧
      (ReachControl G p q → Walk G p u q) ∧ (¬ReachControl G p q → u = []) := by
  by_cases e : p = q
  · subst q
    exact ⟨[],Nat.zero_le _,fun _ => rfl,fun _ => .nil _,fun _ => rfl⟩
  by_cases h : ReachControl G p q
  · obtain ⟨u,hu,hl⟩ := h.simple
    exact ⟨u,hl,fun hh => (e hh).elim,fun _ => hu,fun hh => (hh h).elim⟩
  exact ⟨[],Nat.zero_le _,fun _ => rfl,fun hh => (h hh).elim,fun _ => rfl⟩

theorem silent (hj : Supported J (cycleSpace G)) {i : Fin d} (hi : i ∉ J) : Silent G i := by
  intro u hu
  have he := hj _ (Submodule.subset_span ⟨u,hu,rfl⟩) i hi
  simpa [liftRow] using he

theorem exists_offsets (hw : Run G x w y) (hs : G ⊆ w) (hb : BoundUpdates G M) :
    ∃ c, Offsets G x c (G.length*M) := by
  choose t hl he ht hn using path G x.pc
  have hz : effect (t x.pc) = 0 := by ext;simp [he _ rfl]
  refine ⟨fun p => effect (t p),hz,?_,?_,?_⟩
  · intro q i
    by_cases h : ReachControl G x.pc q
    · exact (effect_bound (ht q h).subset i M (fun a ha => hb a ha i)).trans
        (Nat.mul_le_mul_right _ (hl q))
    · simp [hn q h]
  · intro e ha
    obtain ⟨u,_,_,hu,_⟩ := hw.walk.at_source (hs ha)
    have hc := (ht e.src ⟨_,hu⟩).append (.single ha)
    have hr := (relate hw hs hc (ht e.dst ⟨_,hc⟩)).mem
    have eq : liftRow (effect (t e.src ++ [e])) = liftRow (effect (t e.src)) + liftRow e.change := by
      funext i
      simp [liftRow,effect_append]
    rwa [eq] at hr
  · intro J hj q i hi
    simp only [hz,Pi.zero_apply,sub_zero]
    by_cases h : ReachControl G x.pc q
    · exact Line.supported_floor hw hs (silent hj hi) q (t q) (ht q h)
    · simp [hn q h]

end Offsets
end VASS.Ordinary.Raw.Terminal
