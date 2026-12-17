import Proofs.Upper.MixedDescent.Marks
import Proofs.Upper.MixedLift.Native
import Proofs.Upper.MixedRoute.Task

/-! Each genuine replacement spends its parent's reserve. In the
middle case only the rank-four visits have to be counted. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping

variable {d L N b : ℕ} {e : Entry} {j : Job d}

def Children (j : Job d) (e : Entry) (b N : ℕ) :=
  ∃ u : Tree d (Job d),
    Tree.Lift Job.visit (fun a => a.Valid e b N) N (.visit j.visit) u ∧
    (u.body Job.visit).size ≤ (2*N+1)*N ∧
    Pending.children (quota d e.cap) j.tier (u.items.map (Job.pending N))

theorem original_children (b : ℕ) (hd : d = 6) (he : e.Fits N)
    (ht : j.tier = .original) (hp : 0 < N) (h : Head.Into j.visit e.initial N) :
    Children j e b N := by
  obtain ⟨Z,H,t,hr,hf,kind,_⟩ := h
  let a : Job d := ⟨Z,H,t⟩
  have ha : a.Valid e b N ∧ a.tier ≠ .original := by
    rcases kind with ⟨rfl,hh,hg,hb⟩ | ⟨rfl,hh⟩
    · have hc := he.2.2.1
      have hl : LocalBound Z e.cap := ⟨fun _ h i => (hb.1 _ h i).trans hc,
        fun G hs W hw => (hb.2 G hs W hw).trans hc⟩
      exact ⟨⟨hf.used,hf.space,show dimension H = 5 by omega,hl,.inr ⟨hf,hg⟩⟩,by simp [a]⟩
    exact ⟨⟨hf.used,hf.space,show dimension H = 4 by omega⟩,by simp [a]⟩
  refine ⟨.high a,⟨True.intro,hr.first,hr.last,hr.project,?_⟩,?_,?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ha.1
  · exact Nat.mul_pos (by omega) hp
  rw [ht,Pending.children]
  exact ⟨le_rfl,fun p h => (List.mem_singleton.mp h).symm ▸ ha.2⟩

theorem middle_children (b : ℕ) (ht : j.tier = .framed)
    (h : Trim j.visit e.cap N) : Children j e b N := by
  obtain ⟨s,hs,hr,hc,hl⟩ := h
  let P (a : Job d) := a.Valid e b N ∧ a.tier = .last
  have mark (W : Journey d) (hw : Used W N) (hh : cycleRank W.graph = 4) :
      ∃ a, Job.visit a = W ∧ P a :=
    ⟨⟨W,cycleSpace W.graph,.last⟩,rfl,⟨hw,le_rfl,hh⟩,rfl⟩
  obtain ⟨u,hu,hsize,hcount⟩ := Tree.from_native hs mark
  have hv := hu.visit (W := j.visit) hr
  refine ⟨u,⟨hv.valid,hv.first,hv.last,hv.project,fun a h => (hv.good a h).1⟩,
    hsize.trans (Nat.mul_le_mul_left _ hl),?_⟩
  rw [ht,Pending.children,List.length_map,hcount]
  refine ⟨hc,?_⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact (hu.good a ha).2

theorem last_children (b : ℕ) (e : Entry) (ht : j.tier = .last)
    (h : Lower j.visit N) : Children j e b N := by
  obtain ⟨s,hv,hr,he,hl⟩ := h
  refine ⟨.low s,(Tree.Lift.low hv he).visit hr,
    hl.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  rw [ht,Pending.children]
  rfl

end VASS.Ordinary.Raw.Terminal.Mixed
