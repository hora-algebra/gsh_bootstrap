module

public import GSH.Mixed.Geom.SignalList
public import GSH.Mix.GridAngle

@[expose] public section

/-! Delayed tiling and the actual scalar ruler. The origin in
the reset-free zone may be set at the right endpoint. The program
is applied to all live markers, including ones whose associated
delayed sites were replaced or lie past the end. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Mix.Tiles
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t : Tape α M D g.d} {C : Code α M}
  {x i z : Nat}

structure Tiling (s : GSH.Sites.Scale) where
  N : Int
  D : Int
  B : Int
  positive : 0<D
  program : Program (N*D) B
  narrow : N*D ≤ (s.g:Int)
  short : program.lead < s.g
  nonnegative : 0 ≤ program.delay

namespace Tiling
variable (P : Tiling s) (o : Int) (l : List Int)

def grid := P.program.run o l

theorem valid : Valid (P.N*P.D) P.B (P.grid o l) := P.program.run_ok o l

def scalar (x : Nat) := (anchor P.D (P.N*P.D) (P.grid o l) x).toNat

theorem span (x : Nat) :
    (x:Int) ≤ anchor P.D (P.N*P.D) (P.grid o l) x ∧
    anchor P.D (P.N*P.D) (P.grid o l) x < x+P.N*P.D := by
  obtain ⟨lo,hi⟩ := (P.valid o l).distance_range P.positive x
  unfold anchor
  omega

theorem exact (x : Nat) : (P.scalar o l x:Int) = anchor P.D (P.N*P.D) (P.grid o l) x :=
  Int.toNat_of_nonneg (Int.le_trans (Int.natCast_nonneg _) (P.span o l x).1)

theorem range (x : Nat) : x ≤ P.scalar o l x ∧ P.scalar o l x < x+s.g := by
  have := P.span o l x
  have := P.exact o l x
  have := P.narrow
  omega

theorem monotone (x y : Nat) (order : x≤y) : P.scalar o l x ≤ P.scalar o l y :=
  Int.toNat_le_toNat ((P.valid o l).nondecreasing P.positive (Int.ofNat_le.mpr order))

def ruler : Ruler s where
  scalar := P.scalar o l
  monotone := P.monotone o l
  close := by
    intro x
    have := P.range o l x
    have := s.large
    omega

theorem at_point {v : List Int} {o' : Int}
    (same : P.grid o l x = P.grid o' v x) :
    P.scalar o l x = P.scalar o' v x := by
  simp only [scalar,anchor,distance,mode,top,same] <;> rfl

theorem fixed {u r r' : List Int} {o' y : Int}
    (apart : ∀ z, z ∈ u → z + s.g ≤ y)
    (early : (x:Int)+s.R ≤ y) :
    P.grid o (u++y::r) x = P.grid o' (u++y::r') x := by
  have := P.short
  have := P.nonnegative
  have := s.large
  exact P.program.fixed (fun z h => by have := apart z h; omega) (by omega)

theorem future {v : List Int} {x : Int}
    (one : l.Pairwise (· < ·)) (two : v.Pairwise (· < ·))
    (same : ∀ z, x+P.program.delay < z → (z ∈ l ↔ z ∈ v)) :
    P.grid o l x = P.grid o v x := by
  unfold grid
  rw [P.program.right one,P.program.right two,Ordered.filter_eq one two same]

end Tiling

namespace Timeline
variable (P : Tiling s) (o : Int) (A : Timeline T R s C L D)

def Tiled : Prop := A.ruler = P.ruler o A.marks

def make (T : Action α M V) (R : Raw α g) (C : Code α M) (t : Tape α M D g.d)
    (stop : Nat) (within : stop ≤ (Tape.letters t).length+1)
    (ok : Tape.WellFormed L t) (space : Wide s g.d L) :
    Timeline T R s C L D where
  text := t
  ruler := P.ruler o (ticks s C (Tape.observed T R t) (Tape.letters t).length)
  stop := stop
  within := within
  syntax_ok := ok
  space := space

theorem make_tiled (T : Action α M V) (R : Raw α g) (C : Code α M) (t : Tape α M D g.d)
    (stop : Nat) (within : stop ≤ (Tape.letters t).length+1)
    (ok : Tape.WellFormed L t) (space : Wide s g.d L) :
    (make P o T R C t stop within ok space).Tiled P o := rfl

variable {P o A} {B : Timeline T R s C L D'} {o' : Int}

theorem Tiled.actual (h : A.Tiled P o) (x : Nat) :
    A.chart.scalar x = P.scalar o A.marks x := by
  change A.ruler.scalar x = _
  rw [h]
  rfl

theorem Tiled.range (h : A.Tiled P o) (x : Nat) :
    x ≤ A.chart.scalar x ∧ A.chart.scalar x < x+s.g := by
  rw [h.actual]
  exact P.range o A.marks x

theorem Tiled.anchor (h : A.Tiled P o) (x : Nat) :
    (A.chart.scalar x:Int) = GSH.Mix.Tiles.anchor P.D (P.N*P.D) (P.grid o A.marks) x := by
  rw [h.actual]
  exact P.exact o A.marks x

theorem Tiled.past_grid (_h : A.Tiled P o) (_k : B.Tiled P o') (z : Nat)
    (chosen : A.chart.signal z) (read : ∀ i, i≤z → (A.chart.signal i ↔ B.chart.signal i))
    (x : Nat) (early : x+s.R ≤ z) :
    P.grid o A.marks x = P.grid o' B.marks x := by
  have same : ∀ y : Int, y≤z → (y ∈ A.marks ↔ y ∈ B.marks) := by
    intro y hy
    constructor
    · intro hit
      obtain ⟨i,rfl,seen⟩ := A.natural hit
      exact (B.marked i).mpr ((read i (by omega)).mp seen)
    · intro hit
      obtain ⟨i,rfl,seen⟩ := B.natural hit
      exact (A.marked i).mpr ((read i (by omega)).mpr seen)
  obtain ⟨u,r,r',l,a⟩ := Ordered.common A.sorted B.sorted ((A.marked _).mpr chosen) same
  rw [l,a]
  apply P.fixed
  · intro y mem
    have sort := A.sorted
    rw [l] at sort
    exact A.spaced (by rw [l]; exact List.mem_append_left _ mem)
      ((A.marked _).mpr chosen) (Ordered.before sort mem)
  · omega

theorem Tiled.past (h : A.Tiled P o) (k : B.Tiled P o') (z : Nat)
    (chosen : A.chart.signal z) (read : ∀ i, i≤z → (A.chart.signal i ↔ B.chart.signal i))
    (x : Nat) (early : x+s.R ≤ z) : A.chart.scalar x=B.chart.scalar x := by
  rw [h.actual,k.actual]
  exact P.at_point _ _ (h.past_grid k z chosen read x early)

end Timeline
end
end GSH.Mixed.Geom
