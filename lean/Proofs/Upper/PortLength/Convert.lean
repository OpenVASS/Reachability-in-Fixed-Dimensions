import Proofs.Upper.PortLength.Shorten

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

namespace Model

theorem Local.enlarge (h : A.Local x y P R) (hp : P ≤ Q) : A.Local x y Q R :=
  ⟨h.cols.trans (Nat.mul_le_mul_left _ hp),h.rows.trans (Nat.mul_le_mul_left _ hp),
    fun j i => (h.coeff j i).trans (Gap.exp_mono hp),
    fun j => (h.rhs j).trans (Gap.exp_mono (Nat.add_le_add_left hp R)),h.start,h.finish⟩

theorem Realizes.enlarge (h : A.Realizes J P R) (hp : P ≤ Q) : A.Realizes J Q R :=
  ⟨h.1.enlarge hp,h.2⟩

theorem Ports.realizes (h : A.Ports J P R N) : A.Realizes J P R := by
  refine ⟨⟨h.cols,h.rows,h.coeff,h.rhs,h.start,h.finish⟩,fun v he hv => ?_⟩
  obtain ⟨w,hw,_⟩ := h.restore _ he hv
  exact ⟨w,hw⟩

theorem Realizes.ports (h : A.Realizes J P R) (hg : Shorten k b)
    (hl : 0 < L) (hd : d ≤ L) (hr : L ≤ R) (hj : Ready L (visit J))
    (hk : cycleRank J.graph ≤ k) (hp : P+surcharge L ≤ Q) (hn : elementary b R ≤ N) :
    ∃ F : Model d, F.Ports J Q R N := by
  classical
  let F := A.clipped J L
  have ha : F.Local J.start.stock J.finish.stock Q R := (h.1.clip hd).enlarge hp
  refine ⟨F,ha.cols,ha.rows,ha.coeff,ha.rhs,ha.start,ha.finish,?_⟩
  intro v he hv
  obtain ⟨hs,hx,hy⟩ := h.1.new_floors he
  obtain ⟨w,hw⟩ := h.2 _ hs (fun i => hv (.inl i))
  obtain ⟨u,hu,hm⟩ := hg J L R hl hd hr hj hk (F.input v) (F.output v) w
    (fun i => hv _) (fun i => hv _) hx hy hw
  exact ⟨u,hu,hm.trans hn⟩

end Model

theorem GapPorts.test (h : GapPorts k) : PortTest k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro d J L hL hd h hk
  obtain ⟨g,hg,he⟩ := hc J L hL hd h hk
  refine ⟨g,hg,?_⟩
  intro B R hb hm hr hv
  obtain ⟨A,hA⟩ := he B R hb hm hr hv
  exact ⟨A,hA.realizes⟩

theorem Gap.add_power {D E : ℕ} (hb : 2 ≤ B) (hd : E+2 ≤ D) (he : Q ≤ B) :
    B^E+Q ≤ B^D := by
  have hp : 0 < B := by omega
  have h₁ : B^E ≤ B^(E+1) := Nat.pow_le_pow_right hp (by omega)
  have h₂ : B ≤ B^(E+1) := by
    simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ E+1)
  apply le_trans _ (Nat.pow_le_pow_right hp hd)
  rw [pow_succ B (E+1)]
  exact (Nat.add_le_add h₁ (he.trans h₂)).trans
    (by rw [← mul_two];exact Nat.mul_le_mul_left _ hb)

end VASS.Ordinary.Raw.Chain
