import Statements.MixedRoute
import Proofs.Upper.ProjectedPart.Join
import Proofs.Upper.RankSchedule.Series

/-! A single scale is chosen after collecting the lists from all
intervals, before instantiating any of their panels. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

noncomputable section

variable {d h L M s H S K : ℕ} {I J : Type} [Fintype I]
  {A : Head.Series d h} {F : I → Journey d} {Y : J → Site d}
  {l r : Fin h → ℕ} {Z : (i : Fin h) → Panel d (l i) (r i)}
  {T : (i : Fin h) → History d (l i)} {E : Fin h → ℕ}

def line (A : Head.Series d h) (l r : Fin h → ℕ)
    (Z : (i : Fin h) → Panel d (l i) (r i)) : Lineup d h := ⟨A.gap,l,r,Z⟩

theorem line_eq (hc : ∀ i, Clear (A.slot i) Y s H S K (Z i) (T i) (E i)) :
    (line A l r Z).chain = A.chain :=
  congrArg (Lineup.interleave h A.gap) (funext fun i => (hc i).old)

theorem line_proposed (hv : Gaps A F L) (hs : L ≤ s)
    (hc : ∀ i, Clear (A.slot i) Y s H S K (Z i) (T i) (E i)) :
    (line A l r Z).Proposed F Y s H S := by
  refine ⟨hv.count.trans hs,fun j => (hv.lengths j).trans hs,hv.first.mono hs,
    hv.last.mono hs,fun j => Head.listed_enlarge (hv.low j) hs,
    fun i => (hc i).propose,?_,?_⟩
  · intro i
    change (A.gap i.castSucc).last = (Z i).old.start.stock
    rw [(hc i).old,hv.left]
  · intro i
    change (A.gap i.succ).first = (Z i).old.finish.stock
    rw [(hc i).old,hv.right]

abbrev Indices (t : Fin h → List (Site d)) := (i : Fin h) × Fin (t i).length

def sites (t : Fin h → List (Site d)) (i : Indices t) := (t i.1).get i.2

theorem covers (t : Fin h → List (Site d)) (i : Fin h) : ContainsSites (sites t) (t i) := by
  intro y hy
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  exact ⟨⟨i,j⟩,rfl⟩

theorem indices_le {t : Fin h → List (Site d)}
    (hm : ∀ i, (t i).length ≤ M) (hh : h ≤ L) :
    Fintype.card (Indices t) ≤ size L M := by
  simp only [Indices,Fintype.card_sigma,Fintype.card_fin]
  calc
    ∑ i, (t i).length ≤ ∑ _i : Fin h, M := Finset.sum_le_sum fun i _ => hm i
    _ = h*M := by simp
    _ ≤ L*M := Nat.mul_le_mul_right _ hh
    _ ≤ size L M := Nat.le_add_left ..

theorem common_call : CommonCall := by
  obtain ⟨c,solve⟩ := report_rule
  obtain ⟨a,ha⟩ := terminal_scale c
  refine ⟨a,?_⟩
  intro d h I _ A F L M hv s K ho
  have hl : L ≤ s := by unfold s size; omega
  have hm : M ≤ s := by unfold s size; omega
  unfold Provides at ho
  choose t hn hr hc using ho
  have hy (p : Indices t) : (sites t p).Ready s :=
    (hr p.1 _ (List.get_mem _ p.2)).increase hm
  obtain ⟨W,hW,lo,hi⟩ := ha F (sites t) s (hv.pos.trans_le hl)
    (hv.dim.trans hl) (hv.catalogue.trans hl) (indices_le hn hv.count)
    (fun i => ⟨(hv.ready i).1.mono hl,(hv.ready i).2⟩) hy
  obtain ⟨P,hp,sc⟩ := hW.scale
  obtain ⟨hs,hS⟩ := hW.scale_bounds
  choose l r Z T E hz using fun i =>
    hc i (sites t) W.height W.S (covers t i) hs hS hW.peaks
  have prep := (line_proposed hv hl hz).prepared hW (hv.dim.trans hl) lo hi
  rcases solve (line A l r Z) W.M P W.R W.N W.W W.S W.Q W.T T E
      hW.positive sc hW.fits hp prep (fun i => (hz i).history.enlarge hW.size)
    with h | ⟨i,b,j,hj,hk⟩ | ⟨i,m,f,he⟩
  · rw [line_eq hz] at h
    exact Chain.Exec.weaken h (hW.length _ prep.count)
  · exact ((hz i).high b j hj |>.not_ge (hk.trans hW.marks)).elim
  have hw : W.M ≤ K ∧ W.R ≤ K := by
    have ht := hW.bounded
    unfold K
    omega
  exact ((hz i).free ⟨W.M,W.R,m,f,he,hW.size,hw.1,hw.2,hW.rates,
    hW.store d prep.dim _ (prep.high i).length _⟩).elim

end
end VASS.Ordinary.Raw.Terminal.Mixed
