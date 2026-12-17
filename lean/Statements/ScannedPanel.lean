import Statements.MiddleList

/-! From the two scanned parts and a full middle to a panel.
The determinant only depends on the local graph cap P, even
if L is much larger. Choose it before proposing the sides. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

open Travel

structure SideFit {I : Type} (G : List (Arc d)) (J V : Finset (Fin d))
    (Y : I → Site d) (x : Config d) (w : List (Arc d)) (y : Config d)
    (s h a D E : ℕ) (u : List (Slice d)) : Prop where
  count : u.length ≤ s
  small : ∀ i ∈ V, x.stock i ≤ s
  route : ProposedRoute G J Y s h a D x.pc y.pc V (fun i => x.stock i) u
  design : Slice.Design J E (fun i => x.stock i) u
  close : ∀ i, |(x.stock i : ℝ) + Slice.total u i - y.stock i| ≤ E
  residue : ∀ i, (D : ℤ) ∣ effect w i - Slice.reference u i

structure Centre (F : Journey d) (A : Middle d) (H : Space d) (J : Finset (Fin d))
    (T : Track d l) (B P D : ℕ) (C : Spine d l r) (c : ℕ → Row d) : Prop where
  span : C.space = H
  graph : C.graph = fun k => (T.visit k).graph
  small : Fits (P*P) C.matrix
  positive : 0 < D
  period : D ≤ minorSize d (P*P)
  insert : ∀ {I : Type} (Y : I → Site d) (V W : Finset (Fin d))
    (s h a E : ℕ) (u v : List (Slice d)), B ≤ s →
    BoundUpdates F.graph E →
    SideFit F.graph J V Y F.start A.before A.first s h a D E u →
    SideFit (back F.graph) J W Y F.finish (back A.rest) A.last s h a D E v →
    let Z := Panel.mk F C J c D (.scanned V W u v)
    Z.Proposed Y s h a ∧ Z.Original T.history s E

def ScannedPanel : Prop :=
  ∃ b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J V W : Finset (Fin d)) (H : Space d) (L P X Y U : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    A.Cut F V W X Y U → T.Realizes F.graph A.first A.middle A.last H P →
    ∃ r D, ∃ C : Spine d l r, ∃ c, Centre F A H J T (elementary b L) P D C c

end VASS.Ordinary.Raw.Terminal
