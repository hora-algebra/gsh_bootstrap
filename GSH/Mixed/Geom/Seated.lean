module

public import GSH.Mixed.Geom.Recovery
public import GSH.Counter.Control
public import GSH.CountGate.Loss
public import GSH.CountClock.Silent
public import GSH.CountSupply.Available

@[expose] public section

/-! Binding the same clock to the observed plan and the raw
support control. The exact clock over the input is not mapped
to a separate surrogate. -/
set_option autoImplicit false
namespace GSH.Startup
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
open GSH.Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles

open High Mix.Period
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}


structure Seated (W : Control R) (F : Almanac T R s C L Y)
    (B : Circuit γ C₀ N) extends ContactFit W F B where
  raw : Counter.Fits N.s g
  kind : ∀ n, W.kind n=N.table.kind n
  top : ∀ n, R.top n=(N.s.theta n).toNat
  earlyLeft : 2*(W.pre:Int)≤π.Z
  pins : Pins W
  lamp : pins.lamp=γ

namespace Seated

def actual (setup : Counter.Setup N.s g) (letter : A) (small : (setup.Q₀:Int)=γ.Q)
    {F : Almanac T (setup.toFits.raw letter γ.raw N.table) s C L Y}
    (fit : Fits F B) (width : B.Ys≤N.s.C) (left : 2*(setup.pre:Int)≤π.Z) :
    Seated (setup.control letter γ.raw N.table) F B :=
  { fits := fit
    count := (Int.toNat_of_nonneg (Int.le_of_lt N.s.cp)).symm
    early := by change B.Ys≤(N.s.C.toNat:Int);omega
    raw := setup.toFits
    kind := fun _ => rfl
    top := fun _ => rfl
    earlyLeft := left
    pins := ⟨γ,small,rfl⟩
    lamp := rfl }

variable (h : Seated W F B)
include h

theorem quiet {dst : N.Receiver} (valid : dst.valid) (no : dst.inc=none)
    (low : -1≤x) (high : x≤2*(W.pre:Int)) (z : Nat) :
    W.kind (x+dst.age+z*g.period).toNat=.passive := by
  rw [h.kind,h.raw.period]
  exact CountClock.Machine.signedQuiet valid no low (Int.le_trans high h.earlyLeft) z

theorem directed {dst : N.Receiver} (valid : dst.valid) (no : dst.inc=none)
    (age : directedAge R q (shift f r) r x=dst.age) :
    DirectedQuiet W q (shift f r) r x := by
  intro m z lo hi
  rw [age]
  exact h.quiet valid no lo hi z

theorem all_high (tiny : R.top n<1000) (large : 30*W.C≤n) :
    30*N.s.C≤n ∧ N.s.theta n<1000 := by
  rw [h.count]
  rw [h.top] at tiny
  omega

end Seated
end
end GSH.Startup
