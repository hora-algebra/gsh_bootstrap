module

public import GSH.Boundary.Reduce
public import GSH.CountClock.Kept
public import GSH.Counter.Control

@[expose] public section

set_option autoImplicit false
namespace GSH.Boundary
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}

open CountClock
variable {J X I Z : Type} {π : CountClock.Plan J H X} {d₀ : Nat}
    {N : CountClock.Machine π I Z d₀}
    {l₁ l₂ v₁ : N.Arm} {z₁ z₂ : Int}

structure Counted (W : Control R) (N : CountClock.Machine π I Z d₀) : Prop where
  kind : ∀ n : Nat, W.kind n=N.table.kind n
  trim : ∀ n : Nat, W.trim n=N.table.trim n

theorem counted (e : Counter.Setup N.s g) (v : A) (phase : Nat → High.Line A → Nat) :
    Counted (e.control v phase N.table) N := ⟨fun _ => rfl,fun _ => rfl⟩

namespace Counted
variable (ok : Counted W N)
include ok

theorem passive (v : N.table.read (U.run.count R)=.blank) :
    W.kind (U.run.count R)=.passive := by
  rw [ok.kind,Counter.Table.kind,v];rfl

theorem compatible
    (l : N.Contact (U.run.count R) z₁ (.long l₁) (.long v₁))
    (r : N.Contact (U'.run.count R) z₂ (.long l₂) (.long v₁))
    (ls : N.shifted l₁.tag) (ls' : N.shifted l₂.tag) (rs : N.shifted v₁.tag)
    (agree : N.plain v₁.tag=false → l₁.tag=v₁.tag ∧ l₂.tag=v₁.tag) :
    W.kind (U.run.count R)=W.kind (U'.run.count R) ∧
      (Due U → W.trim (U.run.count R)=W.trim (U'.run.count R)) := by
  cases h : N.plain v₁.tag with
  | true =>
    have x₀ := ok.passive (U:=U) (l.plain ls rs h)
    have x₁ := ok.passive (U:=U') (r.plain ls' rs h)
    exact ⟨x₀.trans x₁.symm,fun d => (d.active (U.bits.1.trans x₀)).elim⟩
  | false =>
    obtain ⟨hl,hr⟩ := agree h
    have eq := (l.pair hl).agrees l.equation (r.pair hr) r.equation
    rw [ok.kind,ok.kind,ok.trim,ok.trim]
    exact ⟨eq.2.1,fun _ => eq.2.2.1⟩

theorem endpoints
    (slide : Slide R w w' b bb)
    (left : Occupies P₀ o U a b) (right : Occupies P₀ o' U' aa bb)
    (l : N.Contact (U.run.count R) z₁ (.long l₁) (.long v₁))
    (r : N.Contact (U'.run.count R) z₂ (.long l₂) (.long v₁))
    (ls : N.shifted l₁.tag) (ls' : N.shifted l₂.tag) (rs : N.shifted v₁.tag)
    (agree : N.plain v₁.tag=false → l₁.tag=v₁.tag ∧ l₂.tag=v₁.tag) (j : Nat) :
    CentralEnd (T:=T) P₀ w o t a b j ↔ CentralEnd (T:=T) P₀ w' o' u aa bb j := by
  obtain ⟨k₀,t₀⟩ := ok.compatible (U:=U) (U':=U') l r ls ls' rs agree
  exact left.central_eq right slide k₀ t₀ j

end Counted

end
end GSH.Boundary
