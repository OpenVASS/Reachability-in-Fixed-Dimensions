import Statements.LevelRoute
import Proofs.Upper.PlaneHead.Offer
import Proofs.Upper.RankPass.Label

/-! The common space is needed only on the visits at the rank cap.
Lower visits use the usual two labels, including after an early split. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Linear Linear.Ordered Linear.Grouping Pair

variable {d r K L : ℕ} {s : Chain d} {H : Space d}

def PendingOffer (r b : ℕ) (e : Entry) (F : Journey d) :=
  cycleRank F.graph = r+2 ∧ Offer r b e F

theorem label_chain {G : Job d → Prop}
    (hH : dimension H = r+2) (hl : L ≤ K) (hs : Chain.Ready L s) (hp : OnPlane H L s)
    (mark : ∀ W : Journey d, Chain.Ready K (.visit W) → r ≤ cycleRank W.graph →
      cycleRank W.graph ≤ r+1 → ∃ a, Job.visit a = W ∧ G a)
    (full : ∀ W : Journey d, Chain.Ready L (.visit W) → cycleSpace W.graph = H →
      Level H L W.start.stock →
      (∃ a, Job.visit a = W ∧ G a) ∨
      ∃ v : Chain d, Chain.Ready K v ∧ v.Represents W.graph W.start W.finish ∧
        Chain.above (r+2) v = 0 ∧ v.size ≤ 2*K+1) :
    ∃ t, Tree.LiftAt Job.visit G r K s t ∧ (t.body Job.visit).size ≤ (2*K+1)*s.size := by
  induction s with
  | visit W =>
    have le : cycleSpace W.graph ≤ H := hp.1
    by_cases he : cycleRank W.graph = r+2
    · have eq : cycleSpace W.graph = H := equal_space le (hH.trans he.symm).le
      rcases full W hs eq hp.2 with ⟨a,rfl,ha⟩|⟨v,hr,hv,hz,hl'⟩
      · exact ⟨_,Tree.LiftAt.high ha,by simp [Tree.body,Chain.size]⟩
      obtain ⟨t,ht,st,_⟩ := Tree.from_ready_at hr hz mark
      exact ⟨_,ht.visit hv,by simpa only [st,Chain.size,Nat.mul_one] using hl'⟩
    have hr : cycleRank W.graph < r+2 := lt_of_le_of_ne ((dim_le le).trans hH.le) he
    have hz : Chain.above (r+2) (.visit W) = 0 := by simp [Chain.above,hr.not_ge]
    obtain ⟨t,ht,st,_⟩ := Tree.from_ready_at (hs.mono hl) hz mark
    exact ⟨_,ht,by simp [st,Chain.size]⟩
  | bridge x y =>
    exact ⟨_,Tree.LiftAt.low (s := .bridge x y) (hs.mono hl) rfl,by simp [Tree.body,Chain.size]⟩
  | join s v ih jh =>
    obtain ⟨t,ht,st⟩ := ih hs.2.1 hp.1
    obtain ⟨u,hu,su⟩ := jh hs.2.2 hp.2
    refine ⟨_,ht.join hu hs.1,?_⟩
    rw [Tree.body,Chain.size,Chain.size,Nat.mul_add]
    exact Nat.add_le_add st su

theorem top_label : ∃ b g, ∀ {d r L : ℕ} {s : Chain d} {H : Space d},
    dimension H = r+2 → (∃ z ∈ H, Available Finset.univ z) → s.Problem L → OnPlane H L s →
    ∃ e : Entry, e.cap = elementary g L ∧ L ≤ e.cap ∧ e.Fits e.cap ∧
    ∃ u, Tree.LiftAt Job.visit (Good true r b (PendingOffer r b e) e e.cap) r e.cap s u ∧
      (u.body Job.visit).size ≤ e.cap := by
  obtain ⟨a,b,ho⟩ := Plane.originals
  obtain ⟨g,hg⟩ := start_size a
  refine ⟨b,g,?_⟩
  intro d r L s H hd pos hs plane
  let U := L + L*Store.width (elementary a L)
  let e : Entry := ⟨L,elementary a L,elementary g L⟩
  obtain ⟨hu,hb,he,ht⟩ := hg L
  have hL : L ≤ U := Nat.le_add_right ..
  have hU : U ≤ e.cap := hu
  refine ⟨e,rfl,hL.trans hU,⟨hL.trans hU,hb,he,le_rfl⟩,?_⟩
  let G := Good (d := d) true r b (PendingOffer r b e) e e.cap
  have mid (W : Journey d) (hw : Chain.Ready U (.visit W)) := mark (r := r) (e := e) true b
    (PendingOffer r b e) W (hw.mono hU)
  have full (W : Journey d) (hw : Chain.Ready L (.visit W)) (eq : cycleSpace W.graph = H)
      (hl : Level H L W.start.stock) :
      (∃ j, Job.visit j = W ∧ G j) ∨
      ∃ v : Chain d, Chain.Ready U v ∧ v.Represents W.graph W.start W.finish ∧
        Chain.above (r+2) v = 0 ∧ v.size ≤ 2*U+1 := by
    have hr : cycleRank W.graph = r+2 := (congrArg dimension eq).trans hd
    rw [← eq] at hl pos
    rcases ho W e.cap hs.dim hw hr hl pos with ⟨v,hv,hp,hz,sz⟩ | offer
    · have le : L*Store.width (elementary a L) ≤ U := Nat.le_add_left ..
      exact .inr ⟨v,hv.mono le,hp,hz,sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _)⟩
    exact .inl ⟨⟨W,cycleSpace W.graph,.original⟩,rfl,.inr ⟨hr,offer⟩,by simp⟩
  obtain ⟨u,hu',size⟩ := label_chain (G := G) hd hL hs.ready plane mid full
  refine ⟨u,⟨hu'.valid.mono hU,hu'.first,hu'.last,hu'.project,hu'.good⟩,?_⟩
  exact size.trans ((Nat.mul_le_mul_left _ hs.size).trans ht)

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
