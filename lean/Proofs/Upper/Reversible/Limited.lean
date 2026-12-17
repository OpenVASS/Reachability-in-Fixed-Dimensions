import Proofs.Upper.Literal.Theorem
import Statements.Reversible

namespace VASS.Ordinary.Raw

open Chain Store Bounds

variable {d L B D M N : ℕ} {J : Journey d} {P : Sheet d}

theorem Flat.ports (h : Flat J.graph J.start J.finish M)
    (hv : BoundUpdates J.graph L) (hd : d ≤ L)
    (hL : L ≤ D) (hm : M ≤ D) (hn : 6 ≤ D) : HasPorts J D := by
  refine ⟨∅,by simp,?_⟩
  intro B R _ hb _ _
  exact Flat.small (J := J) h hv hd (hn.trans hb) (hL.trans hb) (by decide : 0 < 1)
    (by rw [pow_one];exact hm.trans hb) (by omega) R

theorem Sheet.Plain.ports (h : P.Plain J B) (hb : 0 < B) (hd : d ≤ B) :
    HasPorts J B := by
  obtain ⟨n,he⟩ := h.holds
  refine ⟨∅,by simp,?_⟩
  intro M R _ hm _ _
  have hg := fixed_ports (fun _ => Local.plain hb hd h he)
    (Gap.power hb hm) (R := R) le_rfl
  exact ⟨_,hg.realizes⟩

def storageSize (L B : ℕ) := L+L*Store.width B

theorem limited_flat (J : Journey d) (L B : ℕ)
    (hd : d ≤ L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hw : Run J.graph J.start J.word J.finish) (hg : cycleRank J.graph ≤ 3)
    (h : ShallowAt J B) {c : ℕ}
    (hc : ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d)) (L : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 →
      Run G x w y → Flat G x y (elementary c L)) :
    Flat J.graph J.start J.finish (elementary c (storageSize L B)) := by
  obtain ⟨i,⟨w,hs,he⟩,h⟩ := h
  let f := Eliminate.unit i
  let M := storageSize L B
  have hL : L ≤ M := Nat.le_add_right ..
  have h₁ : (product J.graph f B).length ≤ M :=
    (length_bound ..).trans ((Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left ..))
  have h₂ : BoundUpdates (product J.graph f B) M :=
    fun _ e j => (hv _ (edge_facts e).1 j).trans hL
  have hb : InBox J.graph f B J.start J.word := by
    intro u v z e g
    rw [show f = Eliminate.unit i from rfl,Eliminate.read_unit,Int.natAbs_natCast]
    exact h _ _ _ e g
  have hr : cycleRank (product J.graph f B) ≤ 2 := by
    have hh := cycleRank_store (f := f) B
      ⟨w,hs,by rw [cost,show f = Eliminate.unit i from rfl,Eliminate.pair_unit];exact he⟩
    omega
  obtain ⟨u,hu,_⟩ := forward hw hb
  have hf := hc _ _ _ _ M (hd.trans hL) h₁ h₂ hr hu
  exact hf.project hb.start (hb _ [] _ (List.append_nil _).symm hw)

theorem shallow_cost (t : ℕ) :
    ∃ a, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
      d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
      ShallowAt J (elementary t L) → HasPorts J (elementary a L) := by
  obtain ⟨c,hc⟩ := scheme_two
  have h := elementary_start (id : ℕ → ℕ)
  have hg := h.add (h.mul (((Within.const 2).mul (h.elementary t)).add (.const 1)))
  obtain ⟨a,ha⟩ := (hg.elementary c).add (.const 6)
  refine ⟨a,?_⟩
  rintro d J L hd ⟨hl,hv,_,hw,_⟩ hr hs
  have he : elementary c (storageSize L (elementary t L)) + 6 ≤ elementary a L := ha L
  exact Flat.ports (J := J) (limited_flat J L _ hd hl hv hw hr hs hc) hv hd
    ((Nat.le_add_right ..).trans (elementary_ge a L)) (by omega) (by omega)

end VASS.Ordinary.Raw
