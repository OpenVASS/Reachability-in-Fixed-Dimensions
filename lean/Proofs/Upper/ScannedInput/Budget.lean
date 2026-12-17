import Statements.ScannedInput
import Proofs.Upper.SelectedSide.Side
import Proofs.Upper.ResidueStops.Side
import Proofs.Upper.MiddleList.Panel
import Proofs.Upper.RunScan.Series

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l r P D U L M X h B E N : ℕ} {G w : List (Arc d)} {x y : Config d}
  {F : Journey d} {H : Space d} {J W V : Finset (Fin d)}
  {A : Middle d} {T : Track d l} {C : Spine d l r}
  {c : ℕ → Row d} {t : List (Site d)} {m n : List (MovementPlan d)}
  {u : List (Slice d)} {α : Stock d}

theorem SideStock.enlarge {cs : List (Chunk d)}
    (hs : SideStock G J x y cs L B N m) (hn : N ≤ E) :
    SideStock G J x y cs L B E m := by
  have e : (N : ℝ) ≤ E := by exact_mod_cast hn
  exact ⟨hs.parts,hs.dated,hs.count,hs.ready,hs.tests.enlarge hn,
    fun i => (hs.finish i).trans e⟩

structure ScanBudget (d L X B M : ℕ) : Prop where
  small : X ≤ M
  length : L ≤ M
  count : d*B+d*B ≤ M
  lift : L * MiddleData.cap L ^ L ≤ M

theorem scan_budget (b : ℕ) : ∃ a, ∀ {d L X B M : ℕ}, d ≤ L →
    elementary a (L+X+B) ≤ M → ScanBudget d L X B M ∧ elementary b L ≤ M := by
  obtain ⟨c,hc⟩ := MiddleData.sizes
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := (((e.add (e.mul e)).add (e.mul e)).add
    (e.elementary b)).add (e.elementary c)
  refine ⟨a,?_⟩
  intro d L X B M hd hm
  let n := L+X+B
  have hu : n+n*n+n*n+elementary b n+elementary c n ≤ M := (ha n).trans hm
  have hn : L ≤ n := by unfold n;omega
  have hb := elementary_mono b hn
  have hs := (hc L).paths.trans (elementary_mono c hn)
  have hk : d*B ≤ n*n := Nat.mul_le_mul (hd.trans hn) (by unfold n;omega)
  have hx : X ≤ n := by unfold n;omega
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩

theorem ScanBudget.graph (hs : ScanBudget d L X B M) (hd : d ≤ L) (hp : P ≤ L)
    (hl : G.length ≤ L) (hD : 0 < D) (hm : D ≤ minorSize d (P*P)) :
    G.length * D^d ≤ M := by
  have hb : D ≤ MiddleData.cap L := hm.trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ
      (Nat.mul_le_mul hp hp))) _).trans (MiddleData.cap_le hd))
  exact (Nat.mul_le_mul hl ((Nat.pow_le_pow_right hD hd).trans
    (Nat.pow_le_pow_left hb L))).trans hs.lift

end VASS.Ordinary.Raw.Terminal
