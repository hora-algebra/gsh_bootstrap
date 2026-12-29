module

public import GSH.Dispatch.Settlement
public import GSH.PowerTrials.Packed

@[expose] public section

/-! 
The command in each high primary is read through a projection
fixed before the trial's rows and realization are chosen. Attach
the three priority checks to the report of this very frame.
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

structure Station {A M V : Type} {T : Avoider.Action A M V} {p : Param}
    (K : Service T p) {E : Type} (P : Config E K.n K.τ) where
  X : Packing K P
  B : Assembly P A K.k
  name : P.J → Call p M V

namespace Station
variable (S : Station K P)

abbrev F := S.B.F
abbrev G := K.core S.B.F S.X.get
abbrev tag := S.F.Tag
abbrev Answer (H : Type) := Reading p V H M K.n
abbrev Probe (H : Type) := Pulse.Extra (Call p M V) V H M K.n
abbrev Intent (H : Type) := Directed (Call p M V) V H

def cmd (w : Physical.Info K.n E) := S.name (P.before w.2)
def read (t : S.tag) := S.cmd (S.F.info t)

def combine (i j : Physical.Info K.n E) : Intent (p:=p) (M:=M) (V:=V) H :=
  cross (S.cmd i) (S.cmd j) none

theorem agrees {t : S.tag} {j : P.J} {r : Physical.Role K.n}
    {d : K.Base} {o : Option K.Front}
    (same : S.F.info t=(r,S.X.put j d o)) : S.read t=S.name j := by
  simp only [read,cmd,same,S.X.earlier]

structure Calls (p : Param) (M V H : Type) (n : Nat) where
  mark : Option (Directed (Call p M V) V H)
  informed : Pulse.Extra (Call p M V) V H M n
  terminal : Pulse.Extra (Call p M V) V H M n

variable (c : Calls p M V H K.n)

def screen (z : Int) : Decision (Call p M V) V H M K.n :=
  ⟨c.mark,c.informed,c.terminal,S.G.recorded S.combine (S.F.read z)⟩

def result (f : High.Line A) (z r : Int) :=
  S.G.out (S.screen c z).rule f z r

def issued (f : High.Line A) (z r : Int) (w : M) :=
  settle K (S.result c f z r) w

def payment (c : Call p M V) (h : Option H) (w : M)
    (s : Steady p M V H) : Prop :=
  s.command=c ∧ s.start=h ∧ ∀ g, s.before T w c.1.claim g=c.1.data.y

theorem literal (law : Laws T) (e : (S.F.lev K.n).M≤r) (v : V) (g : M) :
    (S.issued c f z r (block T f 0 r)).before T (block T f 0 r) v g=
     (S.result c f z r).action T v g :=
  Dispatch.exact K _ law _ (S.G.out_product _ e).symm g v

theorem causal (e : (S.F.lev K.n).M≤r) (same : Mix.Period.Same 0 r f h) (w : M) :
    S.issued c f z r w=S.issued c h z r w := by
  rw [issued,issued,result,result,S.G.out_visible _ e same]

theorem sent {i : In p V} {o : Out p M V} {d : Option H}
    (yes : S.G.triggered (S.screen c z) f z (request i o,d)) (w : M) :
    payment (T:=T) (pair i o) d w (S.issued c f z r w) :=
  direct K _ (S.G.correct (S.screen c z) (r:=r) yes) _

end Station
end
end GSH.Dispatch
