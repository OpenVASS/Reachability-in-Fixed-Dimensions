import Proofs.Upper.Pointed.Theorem
import Proofs.Upper.Mixed.Theorem
import Statements.Narrow

namespace VASS.Ordinary.Raw.Reward.Narrow

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Plane Bits

variable {js : List (Journey d)} {bs : List (Arc d)} {U : Journey d}

theorem merge (hw : Itinerary js bs x w y) (he : bs ⊆ G)
    (hd : d ≤ X) (hX : 0 < X) (hv : BoundUpdates G (2^X))
    (hf : ∀ J ∈ js, Compact G J.start J.finish N R) :
    Compact G x y (js.length*(N+X)) R := by
  induction hw with
  | last J =>
    exact (hf J List.mem_cons_self).enlarge (by simp)
  | @step J js bs e z w y ha _ ih =>
    obtain ⟨hg,hs⟩ := List.cons_subset.mp he
    have ht := ih hs (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    have hb : Compact G J.finish z X R :=
      Compact.word (.single hg ha) hd hX hv (by
        rw [List.length_singleton,one_mul];exact Gap.exp_mono (Nat.le_add_left ..))
    apply ((hf J List.mem_cons_self).join (hb.join ht)).enlarge
    rw [List.length_cons,Nat.succ_mul];omega

theorem slots :
    ∃ a b, ∀ {d : ℕ} (J U : Journey d) (X R L M K : ℕ),
      6 ≤ X → d ≤ X → L ≤ 2^X → M ≤ 2^X →
      cycleRank J.graph = 3 → PreparedRoute J U L M K → Pointed U.graph (2^X) →
      Compact J.graph J.start J.finish (K*(X^a+(X^b+X)+X)) R := by
  obtain ⟨a,ha⟩ := pointed_plane
  obtain ⟨b,hb⟩ := Small.bits.exp.line.data.bound
  refine ⟨a,b,?_⟩
  intro d J U X R L M K hX hd hL hM hk hu hp
  obtain ⟨hr,js,bs,hs,hl,hf⟩ := hu
  have hv : BoundUpdates U.graph (2^X) := fun _ e i => (hr.updates _ e i).trans hL
  apply Compact.reduce _ hr
  apply Compact.enlarge _ (Nat.mul_le_mul_right _ hl)
  apply merge hs.itinerary hs.bridges hd (by omega) hv
  intro A hA
  have h := hs.slots A hA
  have h₁ := h.length_le.trans (hr.length.trans hM)
  have h₂ : BoundUpdates A.graph (2^X) := fun _ e => hv _ (h.sub e)
  have h₃ := (cycleRank_mono h.sub).trans_lt hr.rank
  apply Compact.mono _ h.sub
  by_cases he : cycleRank A.graph ≤ 1
  · have ht := hb ⟨X,d,hX,hd⟩
    apply Compact.enlarge _ (Nat.le_add_left ..)
    apply compact_line _ _ _ _ (2^X) _ _ (hd.trans (Gap.exp _)) h₁ h₂ he h.run
      (by omega) (by omega)
    exact ht.trans (Gap.exp_mono (Nat.le_add_right ..))
  have H : Pointed A.graph (2^X) := by
    obtain ⟨f,hf,hp⟩ := hp
    exact ⟨f,hf,fun p w hw => hp p w (hw.mono h.sub)⟩
  have hfl : Floors A.graph A.start :=
    fun i hi => (hf A hA (by omega) i
      (Classical.byContradiction fun h => hi (live_iff.mpr h))).1
  exact (ha _ _ _ _ X R hX hd h₁ h₂ (by omega) H h.run (links h.strong).2.2
    hfl).enlarge (Nat.le_add_right ..)

end VASS.Ordinary.Raw.Reward.Narrow
