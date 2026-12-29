module

public import GSH.Intervals.Interval
public import GSH.Early.Board

@[expose] public section

/-! Width and output types of the projected arithmetic
tables are fixed before the count clock. -/
set_option autoImplicit false
namespace GSH.Intervals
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
open Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}

abbrev zone (s : GSH.Sites.Scale) := 10*s.δ

abbrev Slot (s : GSH.Sites.Scale) := Fin (40*s.δ+1)
abbrev Table (s : GSH.Sites.Scale) (S : Dispatch.Station K P) := Slot s → Docket S

def Slot.valAt (s : GSH.Sites.Scale) (j : Slot s) := (j.val:Int)-20*s.δ

include E₀ in
theorem tables : Listed (Table s S) :=
  Stages.listed_pi (Listed.fin _) (fun _ => E₀.listed)

def put (s : GSH.Sites.Scale) (B : Circuit γ C₀ N) (ρ : CountClock.Pitch π)
    (n : Int) : Table s S :=
  fun j => B.record ρ (ρ.q*n+Slot.valAt s j)

def consult (s : GSH.Sites.Scale) (Y₀ : Table s S) (x : Int) : Docket S :=
  if a : -20*(s.δ:Int) ≤ x ∧ x ≤ 20*(s.δ:Int) then Y₀ ⟨(x+20*s.δ).toNat,by omega⟩
  else quietDocket S

theorem consult_put (ok : -20*(s.δ:Int)≤x ∧ x≤20*(s.δ:Int)) (n : Int) :
    consult s (put s B ρ n) x=B.record ρ (ρ.q*n+x) := by
  rw [consult,dite_eq_left ok,put]
  congr 2
  unfold Slot.valAt
  simp only
  omega

def ask (s : GSH.Sites.Scale) (table : Y → Table s S) (z : Int) :
    Option (Y × Int) → Docket S
  | none => quietDocket S
  | some (y,x) => consult s (table y) (x-z)

end
end GSH.Intervals
