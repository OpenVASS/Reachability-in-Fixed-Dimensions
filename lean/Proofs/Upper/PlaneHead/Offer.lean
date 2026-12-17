import Proofs.Upper.PlaneHead.Drop

/-! Keep a known-level original as a single pending visit until a price
is reported. The first bounded coordinate, if found, splits the slot
before the first scan. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Linear Linear.Ordered Linear.Grouping Pair

theorem originals :
    ∃ a b, ∀ {d r L : ℕ} (F : Journey d) (C : ℕ),
      d ≤ L → Chain.Ready L (.visit F) → cycleRank F.graph = r+2 →
      Level (cycleSpace F.graph) L F.start.stock →
      (∃ z ∈ cycleSpace F.graph, Available Finset.univ z) →
      Split r F L (elementary a L) ∨ Offer r b ⟨L,elementary a L,C⟩ F := by
  obtain ⟨a,ha⟩ := first_panel
  obtain ⟨b,hb⟩ := price_drop
  obtain ⟨c,hc⟩ := original_bound b
  refine ⟨a,c,?_⟩
  intro d r P F C hd hr h level pos
  have hu := Used.of_ready hr
  rcases ha F Finset.univ P hd hr (by simp [Supported]) pos with ⟨i,_,hi⟩ | later
  · exact .inl (early_split hu h pos i hi)
  obtain ⟨z,hz,hsign⟩ := pos
  have hp : Positive (cycleSpace F.graph) := ⟨Finset.univ,z,by simp [Supported],hz,hsign⟩
  right
  intro M s K hs hk
  let B := elementary a P
  have hB : B ≤ s := hs
  have hP : P ≤ s := (Nat.le_add_right ..).trans ((elementary_ge a P).trans hB)
  have hcap := hc P B K (hB.trans hk)
  rcases later _ _ K (Finset.subset_univ _) (Finset.subset_univ _)
      (Head.small_limit _ _) (Head.small_limit _ _) with hi | ⟨n,I,hi⟩
  · have hd' := hb F hd hu h level hp hi
    exact .inl (hd'.mono ((elementary_mono b (Nat.add_le_add_left (Nat.le_add_right ..) _)).trans hcap))
  by_cases changed : Into r F P (elementary c (P+K))
  · exact .inl changed
  refine .inr ⟨[],Nat.zero_le _,by simp,?_⟩
  intro J Y H S _ _ _ _
  refine ⟨1,n,I,History.one F,0,hi.old,hi.proposed Y s H S hs,hi.actual s hs,?_,?_⟩
  · intro v i he
    cases v
    · rw [hi.left] at he
      simpa only [Panel.stock,Panel.left,Bool.false_eq_true,if_false,hi.old] using Head.large he
    · rw [hi.right] at he
      simpa only [Panel.stock,Panel.right,if_true,hi.old] using Head.large he
  · rintro ⟨m,u,y,f,he,hm,_,_,ht,hw⟩
    have hl : F.graph.length ≤ 2^m :=
      hr.1.trans ((hP.trans hm).trans Nat.lt_two_pow_self.le)
    have hbox : Head.box d F.graph.length m u ≤ K+K :=
      Nat.add_le_add ht (by simpa only [Nat.add_zero,Nat.mul_one] using hw _ hl)
    have hdrop := hb F hd hu h level hp (Head.reported hi he)
    exact changed (hdrop.mono ((elementary_mono b (by unfold Head.box at hbox; omega)).trans hcap))

variable {d r b X N : ℕ} {e : Entry} {j : Job d} {P : Journey d → Prop}

theorem event (hr : cycleRank j.visit.graph = r+2) (he : e.Fits N)
    (ht : j.tier = .original) (hp : 0 < N) (h : Into r j.visit e.initial N) :
    Event r b P e X N j := by
  obtain ⟨Z,H,hz,hf,kind⟩ := h
  have slot : ∃ a : Job d, a.visit = Z ∧ Valid r b P e N a ∧
      a.tier ≠ .original ∧ dimension H < r+2 := by
    rcases kind with ⟨hh,hg,hb⟩ | hh
    · have hc := he.2.2.1
      have hl : LocalBound Z e.cap := ⟨fun _ h i => (hb.1 _ h i).trans hc,
        fun G hs W hw => (hb.2 G hs W hw).trans hc⟩
      exact ⟨⟨Z,H,.framed⟩,rfl,⟨hf.used,hf.space,hh,hl,.inr ⟨hf,hg⟩⟩,by simp,by omega⟩
    exact ⟨⟨Z,H,.last⟩,rfl,⟨hf.used,hf.space,hh,.inl hf⟩,by simp,by omega⟩
  obtain ⟨a,ha,hv,hne,lt⟩ := slot
  subst Z
  refine .inr ⟨.high a,True.intro,⟨hz.first,hz.last,?_,hz.project⟩,hp,?_,?_⟩
  · intro i hi
    have hlt : cycleRank a.visit.graph < i :=
      (dim_le hf.space).trans_lt (lt.trans (hr ▸ hi))
    change Chain.above i (.visit a.visit) = 0
    rw [Chain.above,if_neg hlt.not_ge]
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact hv
  · rw [ht,Pending.children]
    exact ⟨le_rfl,fun p h => (List.mem_singleton.mp h).symm ▸ hne⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
