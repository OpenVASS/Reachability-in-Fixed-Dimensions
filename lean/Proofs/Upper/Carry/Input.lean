import Proofs.Upper.Carry.Base
import Proofs.Upper.MixedLift.Ready
import Proofs.Upper.MixedDescent.Opening

/-! Distinguish inherited intervals from the visits that enter a new
pair of ranks. An inherited interval has no local rank obligation. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Carry

open Budget Linear Linear.Ordered Linear.Grouping

variable {d L K w : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α}
  {j : Job d} {P : Journey d → Prop}

def entry (L : ℕ) : Entry := ⟨0,0,L⟩

def Good (P : Journey d → Prop) (L K : ℕ) (j : Job d) :=
  (j.tier = .original → P j.visit) ∧
  (j.tier ≠ .original → j.Valid (entry L) 0 K)

def Live (F : α → Journey d) (t : Tree d α) (L K w : ℕ) :=
  L ≤ K ∧ ∃ u : Tree d (Job d),
    Tree.Lift Job.visit (Good (fun Z => ∃ i ∈ t.items, F i = Z) L K) K (t.body F) u ∧
    (u.body Job.visit).size ≤ K ∧ u.weight (fee (entry L) K) = w

theorem fits (hp : 0 < L) (hl : L ≤ K) : (entry L).Fits K :=
  ⟨Nat.zero_le _,Nat.zero_le _,hp,hl⟩

theorem Good.mono {N : ℕ} (h : Good P L K j) (hk : K ≤ N) : Good P L N j :=
  ⟨h.1,fun ht => (h.2 ht).mono hk⟩

theorem mark (P : Journey d → Prop) (W : Journey d) (h : Used W L)
    (h4 : 4 ≤ cycleRank W.graph) (h6 : cycleRank W.graph < 6) :
    ∃ j : Job d, j.visit = W ∧ Good P L L j := by
  by_cases he : cycleRank W.graph = 4
  · exact ⟨⟨W,cycleSpace W.graph,.last⟩,rfl,(by intro eq; cases eq),fun _ => ⟨h,le_rfl,he⟩⟩
  have hr : cycleRank W.graph = 5 := by omega
  exact ⟨⟨W,cycleSpace W.graph,.framed⟩,rfl,(by intro eq; cases eq),
    fun _ => ⟨h,le_rfl,hr,local_bound h,.inl h.length⟩⟩

theorem label (ht : t.ReadyAt F 6 L) (hp : ∀ i ∈ t.items, P (F i)) :
    ∃ u, Tree.Lift Job.visit (Good P L L) L (t.body F) u ∧
      (u.body Job.visit).size = (t.body F).size := by
  induction t with
  | low s =>
    obtain ⟨u,hu,hs,_⟩ := Tree.from_ready ht.1 ht.2 (mark P)
    exact ⟨u,hu,hs⟩
  | high i =>
    let j : Job d := ⟨F i,⊥,.original⟩
    have hj : Good P L L j :=
      ⟨fun _ => hp i List.mem_cons_self,fun ne => (ne rfl).elim⟩
    exact ⟨.high j,Tree.Lift.high hj,rfl⟩
  | join s t ih jh =>
    obtain ⟨u,hu,eu⟩ := ih ht.2.1 (fun i hi => hp i (List.mem_append_left _ hi))
    obtain ⟨v,hv,ev⟩ := jh ht.2.2 (fun i hi => hp i (List.mem_append_right _ hi))
    exact ⟨u.join v,hu.join hv ht.1,congrArg₂ Nat.add eu ev⟩

theorem start (ht : t.Input F 6 L) : ∃ w ≤ opening d L, Live F t L L w := by
  obtain ⟨u,hu,hs⟩ := label (P := fun Z => ∃ i ∈ t.items, F i = Z) ht.ready
    (fun i hi => ⟨i,hi,rfl⟩)
  have h := hs.le.trans ht.size
  exact ⟨_,initial_weight u (entry L) h rfl,le_rfl,u,hu,h,rfl⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Carry
