import Proofs.Upper.RankSchedule.Entry
import Proofs.Upper.FirstPanel.Theorem

/-! The early coordinate store and the two later price stores
of an original slot. The latter use the actual run for the box
and project arbitrary new ports back through the same interval. -/

namespace VASS.Ordinary.Raw.Terminal

open Budget Linear Linear.Ordered Linear.Grouping

namespace Head

variable {d L B M : ℕ} {F : Journey d}

theorem one_child {t : Tier} (ht : t ≠ .original)
    (B : ℕ) (u v : List (Pending d)) (a b : Bool → Finset (Fin d)) :
    let l := u ++ (⟨.original,a⟩ : Pending d)::v
    let r := u ++ (⟨t,b⟩ : Pending d)::v
    Pending.Change B l r ∧ Pending.total B r < Pending.total B l := by
  have hc : Pending.children B .original [(⟨t,b⟩ : Pending d)] := by
    simp [Pending.children,ht]
  have h := Pending.Change.replace u v ⟨.original,a⟩ _ hc
  rw [List.append_assoc] at h
  exact ⟨h,h.lt⟩

theorem reported {n R : ℕ} {I : Panel d 1 n} {U V : Finset (Fin d)} {m f}
    (hp : First F Finset.univ U V B I) (hr : I.Reported (History.one F) M R 0 m f) :
    OnePrice F (Lineup.priceLimit M) (Panel.boxSize d 1 M R 0 F.graph.length) := by
  have ha : Active I.stem.space (f 0) := hr.prices.active 0
  rw [hp.space] at ha
  have hs := (hr.store 0).1
  exact ⟨f 0,ha,hr.prices.bound 0,hs.sign,hs.box⟩

theorem price_drop : ∃ b, ∀ {d L B M : ℕ} (F : Journey d),
    d ≤ L → Used F L → cycleRank F.graph = d → OnePrice F B M →
    Into F L (elementary b (entry L + (B+M))) := by
  obtain ⟨b,hb⟩ := frame_drop
  refine ⟨b,?_⟩
  rintro d L B M F hd hu h ⟨f,ha,hf,hs,hm⟩
  have hp : Positive (cycleSpace F.graph) := by
    rw [entire h]
    exact ⟨Finset.univ,fun _ => 1,fun _ _ _ hi => (hi (Finset.mem_univ _)).elim,
      Submodule.mem_top,fun _ => zero_le_one,fun _ _ => zero_lt_one⟩
  obtain ⟨Z,H,hz,hZ,_,hk⟩ := hb F (cycleSpace F.graph) f (entry L) (B+M)
    (by unfold entry; omega) (at_entry hu h) hp ha
    (fun i => (hf i).trans (Nat.le_add_right ..)) hs
    (fun u v y e g => (hm u v y e g).trans (Nat.le_add_left ..))
  unfold cycleRank at h
  rw [h] at hk
  rcases hk with ha | ha
  · exact ⟨Z,H,Tier.framed,hz,hZ,.inl ⟨rfl,ha⟩,one_child (by decide)⟩
  exact ⟨Z,H,Tier.last,hz,hZ,.inr ⟨rfl,ha⟩,one_child (by decide)⟩

end Head

theorem head_progress : HeadProgress := by
  obtain ⟨a,ha⟩ := first_panel
  obtain ⟨b,hb⟩ := Head.price_drop
  refine ⟨a,b,?_⟩
  intro d F L hd hr h B
  have hu := Used.of_ready hr
  have hv : ∃ z ∈ cycleSpace F.graph, Available Finset.univ z := by
    rw [Head.entire h]
    exact ⟨fun _ => 1,Submodule.mem_top,fun _ => zero_le_one,fun _ _ => zero_lt_one⟩
  rcases ha F Finset.univ L hd hr (by simp [Supported]) hv with ⟨i,_,hi⟩ | hp
  · exact .inl (Head.early_split hu h i hi)
  refine .inr (fun U V X hx hy => ?_)
  rcases hp U V X (Finset.subset_univ _) (Finset.subset_univ _) hx hy with he | ⟨n,I,hi⟩
  · exact .inl (hb F hd hu h he)
  exact .inr ⟨n,I,hi,fun _ _ _ _ he => hb F hd hu h (Head.reported hi he)⟩

end VASS.Ordinary.Raw.Terminal
