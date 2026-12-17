import Proofs.Upper.Minima.Offsets

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}
    {F : ℕ → List (Arc d)} {m : ℕ → Row d}

def make (g : Fin d → Fin d) (h : Fin d → ℕ) (o : ℕ → Stocking d) : GuardMap d where
  index := g
  weight := h
  offset := o
  update e i := if g i = i then (h i : ℤ)*e.change i + o e.src i - o e.dst i else 0

variable {o : ℕ → Stocking d}

theorem sound (hf : Paths J L F) (hh : J.instanceOf.stronglyConnected)
    (hp : Partition J.graph g h) (ho : Offsets g (value h J.start F) m o s B)
    (hw : ∀ i, 0 < h i) : (make g h o).Sound J.graph := by
  refine ⟨hw,hp.fixed,fun _ _ i hi => if_neg hi,?_⟩
  intro e he i
  have := independent hf hh hp ho he (hp.fixed i)
  dsimp only [make]
  rw [if_pos (hp.fixed i),this,sub_add_cancel]

def bound (M L : ℕ) := M + M*L + 4*(M*(L*L))

theorem updates (hv : BoundUpdates G L) (hw : ∀ i, h i ≤ M)
    (ho : ∀ p i, o p i ≤ 4*(M*(L*L))) :
    BoundUpdates (G.map (make g h o).edge) (bound M L) := by
  intro e he i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have h₁ := ho a.src i
  have h₂ := ho a.dst i
  have h₃ : ((h i : ℤ) * a.change i).natAbs ≤ M*L := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hw _) (hv _ ha _)
  dsimp only [edge,make,bound]
  split <;> omega

theorem construct (hh : J.instanceOf.stronglyConnected)
    (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hp : Partition J.graph g h) (hw : ∀ i, h i ≤ M) (h₀ : ∀ i, 0 < h i) :
    ∃ f : GuardMap d, ∃ s X, f.index = g ∧ f.weight = h ∧ f.Sound J.graph ∧
      f.Small (bound M L) ∧ f.Tight s ∧ f.Ties s J.start X ∧
      BoundUpdates (J.graph.map f.edge) (bound M L) := by
  obtain ⟨F,hF⟩ := paths hh hl
  choose m hm using fun p => minima hp.fixed (value h J.start F p)
  obtain ⟨o,s,ho⟩ := offsets hm (hF.displacement hv hw)
  let f := make g h o
  let X : Config d := ⟨J.start.pc,fun i => (m J.start.pc i).toNat⟩
  have hs : f.Small (bound M L) :=
    ⟨fun i => (hw i).trans (by unfold bound;omega),fun p i => (ho.bound p i).trans (Nat.le_add_left ..)⟩
  exact ⟨f,s,X,rfl,rfl,sound hF hh hp ho h₀,hs,ho.tight,⟨rfl,initial hF hm ho⟩,
    updates hv hw ho.bound⟩

end VASS.Ordinary.Raw.Minimum
