module

public import GSH.Incidence.Extension

@[expose] public section

/-!
Regularity of the whole response table for all scalar inputs
and all three exceptional probes at a marked high visit.
Even parameters referring to a distant anchor can be supplied
after this table has been computed.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
open Cold
variable {Y : Type} {d i j : Nat} {w : Geom.Tape A M Y d}
    (u : A)

open Geom Geom.Tape

def words (w : Geom.Tape A M Y d) (i j : Nat) (c : Calls p M V H K.n) (z : Int) :=
  S.sample c u (letters (between w i j)) z

def inspect (w : Geom.Tape A M Y d) (i j : Nat) (c : Calls p M V H K.n) (z : Int) :=
  settle K (S.words u w i j c z) (prod T (between w i j))

theorem inspect_real (h : i+S.widthAt≤j) (k : j≤headAt w) :
    S.inspect u w i j c z = S.issued c (fromGap u w i) z (j-i:Int) (prod T (between w i j)) := by
  rw [inspect,issued,words,←cut_between u (show i≤j by omega) k,S.sampled c u (by omega)]

theorem wordTest (ha : Listed A) (hm : Listed M) :
    Observable (fun s : Word A => fun c : Calls p M V H K.n => S.sample c u s) :=
  ((Observable.initial ha S.widthAt).two ((Observable.mult T hm).skip S.widthAt)
    (fun l r (c : Calls p M V H K.n) z => extend T (S.localRead c u l z) r))

theorem wordArc (ha : Listed A) (hm : Listed M) :
    Arc (S.words (H:=H) (Y:=Y) (d:=d) u) :=
  Arc.sectionTest ((S.wordTest u ha hm).via Passes.letters)

theorem inspectArc (ha : Listed A) (hm : Listed M) :
    Arc (S.inspect (H:=H) (Y:=Y) (d:=d) u) :=
  (S.wordArc u ha hm).two (Arc.product T hm) (fun f w c z => settle K (f c z) w)

theorem inspectAt {j : Geom.Tape A M Y d → Nat → Nat → Calls p M V H K.n}
    {a : Geom.Tape A M Y d → Nat → Nat → Int}
    (ha : Listed A) (hm : Listed M) (probe : Arc j) (scalar : Arc a) :
    Arc (fun w i k => S.inspect u w i k (j w i k) (a w i k)) :=
  ((S.inspectArc u ha hm).two probe (fun f c => f c)).two scalar (fun f z => f z)

end Station
end
end GSH.Dispatch
