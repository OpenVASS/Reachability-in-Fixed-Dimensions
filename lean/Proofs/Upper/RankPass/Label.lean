import Proofs.Upper.RankPass.Change
import Proofs.Upper.MixedTree.InitialAt
import Proofs.Upper.MixedStart.Theorem

/-! Mark each visit to a new rank, retaining inherited labels for
internal calls. At the top the first test can split a full-rank visit. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem mark (top : Bool) (b : ℕ) (P : Journey d → Prop)
    (W : Journey d) (hw : Chain.Ready e.cap (.visit W)) (lo : r ≤ cycleRank W.graph)
    (hi : cycleRank W.graph ≤ r+1) :
    ∃ j : Job d, j.visit = W ∧ Good top r b P e e.cap j := by
  have h := Used.of_ready hw
  by_cases hr : cycleRank W.graph = r
  · refine ⟨⟨W,cycleSpace W.graph,.last⟩,rfl,⟨h,le_rfl,hr,.inr (.inl (local_bound h))⟩,?_⟩
    simp
  have hr' : cycleRank W.graph = r+1 := by omega
  exact ⟨⟨W,cycleSpace W.graph,.framed⟩,rfl,⟨h,le_rfl,hr',local_bound h,.inl hw⟩,
    fun _ => ⟨(by intro eq; cases eq),fun _ => h.length⟩⟩

theorem internal_label {α : Type} {F : α → Journey d} {v : Tree d α}
    (hv : v.ReadyAt F (r+2) L) (hp : ∀ i ∈ v.items, P (F i)) :
    ∃ u, Tree.LiftAt Job.visit (Good false r 0 P (Carry.entry L) L) r L (v.body F) u ∧
      (u.body Job.visit).size = (v.body F).size := by
  induction v with
  | low s =>
    obtain ⟨u,hu,hs,_⟩ :=
      Tree.from_ready_at hv.1 hv.2 (mark (e := Carry.entry L) false 0 P)
    exact ⟨u,hu,hs⟩
  | high i =>
    let j : Job d := ⟨F i,⊥,.original⟩
    have h := hp i List.mem_cons_self
    have hj : Good false r 0 P (Carry.entry L) L j :=
      ⟨.inr h,fun _ => ⟨fun _ => h,by intro eq; cases eq⟩⟩
    exact ⟨.high j,Tree.LiftAt.high hj,rfl⟩
  | join v w ih jh =>
    obtain ⟨u,hu,eu⟩ := ih hv.2.1 (fun i hi => hp i (List.mem_append_left _ hi))
    obtain ⟨p,hp',ep⟩ := jh hv.2.2 (fun i hi => hp i (List.mem_append_right _ hi))
    exact ⟨u.join p,hu.join hp' hv.1,congrArg₂ Nat.add eu ep⟩

theorem top_label : ∃ b g, ∀ {d r L : ℕ} {s : Chain d}, d = r+2 → s.Problem L →
    ∃ e : Entry, e.cap = elementary g L ∧ L ≤ e.cap ∧ e.Fits e.cap ∧
    ∃ u, Tree.LiftAt Job.visit (Good true r b (fun _ => False) e e.cap) r e.cap s u ∧
      (u.body Job.visit).size ≤ e.cap := by
  obtain ⟨a,b,ho⟩ := originals
  obtain ⟨g,hg⟩ := start_size a
  refine ⟨b,g,?_⟩
  intro d r L s hd hs
  let U := L + L*Store.width (elementary a L)
  let e : Entry := ⟨L,elementary a L,elementary g L⟩
  obtain ⟨hu,hb,he,ht⟩ := hg L
  have hL : L ≤ U := Nat.le_add_right ..
  have hU : U ≤ e.cap := hu
  refine ⟨e,rfl,hL.trans hU,⟨hL.trans hU,hb,he,le_rfl⟩,?_⟩
  let G := Good (d := d) true r b (fun _ => False) e e.cap
  have mid (W : Journey d) (hw : Chain.Ready U (.visit W)) := mark (r := r) (e := e) true b
    (fun _ => False) W (hw.mono hU)
  have full (W : Journey d) (hw : Chain.Ready L (.visit W)) (hr : cycleRank W.graph = d) :
      (∃ j, Job.visit j = W ∧ G j) ∨
      ∃ v : Chain d, Chain.Ready U v ∧ v.Represents W.graph W.start W.finish ∧
        Chain.above d v = 0 ∧ v.size ≤ 2*U+1 := by
    rcases ho W L hs.dim hw hr with ⟨v,hv,hp,hz,sz⟩ | offer
    · have le : L*Store.width (elementary a L) ≤ U := Nat.le_add_left ..
      exact .inr ⟨v,hv.mono le,hp,hz,sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _)⟩
    exact .inl ⟨⟨W,cycleSpace W.graph,.original⟩,rfl,.inl ⟨hd,hr,offer⟩,by simp⟩
  obtain ⟨u,hu',size⟩ := Tree.from_initial_at (F := Job.visit)
    (Good := G) hd hL hs.ready mid full
  refine ⟨u,⟨hu'.valid.mono hU,hu'.first,hu'.last,hu'.project,hu'.good⟩,?_⟩
  exact size.trans ((Nat.mul_le_mul_left _ hs.size).trans ht)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
