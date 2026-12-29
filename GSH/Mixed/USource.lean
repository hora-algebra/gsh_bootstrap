module

public import GSH.Mixed.CountU

@[expose] public section

/-!
The high request issued from a genuine U slot. Its control is
that of a high response and its comparison record that of a
low opportunity. Its subtraction is performed only if it pays.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

def settleDebt (K : Dispatch.Service T p) (x y : V) (pre g : M) :=
  K.B.correct (T.act x (T.mul pre g)) y

def ticketU (K : Dispatch.Service T p) (x : V) (pre : M) (r : Response p M V)
    (a : Rank p) : Ticket p M V :=
  ⟨.high r.action (r.options a).goal,settleDebt K x r.y pre⟩

def billU (K : Dispatch.Service T p) (x : V) (pre : M)
    (r : Option (Out p M V)) (a : Option (Rank p)) :=
  r.bind fun r => a.bind fun a =>
    if (r.1.options a).fresh then some (ticketU K x pre r.1 a) else none

namespace Almanac
variable (F) (S : Station K P) (reg : Pilot.Registry I num S.F.N) (step : Int)

def askU (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  if F.uTimely S w i j then
   billU K (F.debit S reg step (erase w) i) (prod T (between (erase w) i j))
     (F.uData S (erase w) i) (F.uRank S (erase w) i j)
  else none

theorem u_ask (ready : West.Ready S s step) : Arc (F.askU S reg step) := by
  have j := ((F.debit_marked S reg step ready).left.two (Arc.product T F.hm)
    (billU K)).two (F.u_marked S).left (fun f o => f o)
  exact (F.u_timely S).two (j.two (F.u_rank S) (fun f o => f o)).erase
    (fun yes u => if yes then u else none)

variable {F S step} {reg : Pilot.Registry I num S.F.N} {o : Ticket p M V}

theorem u_valid (h : F.askU S reg step w i j=some o) : F.uTimely S w i j := by
  rw [askU] at h
  split at h
  · assumption
  contradiction

theorem u_transfer (ready : West.Ready S s step) (h : CommonSite F r w v q)
    (u : a.Known L (erase w)) (le : j≤q) (x : F.askU S reg step w a.output j=some o) :
    F.askU S reg step v a.output j=some o := by
  have e := u_valid x
  have k := e.shared h le
  have early := Nat.lt_of_lt_of_le e.bounds.1 (Nat.le_trans e.bounds.2 le)
  have eq := same_interval (h.same.shorter le)
    (Nat.le_trans (Nat.le_of_lt e.bounds.1) e.bounds.2)
  rw [askU,ite_eq_left e,h.debit (reg:=reg) ready u early,eq,k.same,e.same_rank h le] at x
  rw [askU,ite_eq_left (e.transfer h le)]
  exact x

theorem u_unique {o' : Ticket p M V} (x : F.askU S reg step w i j=some o)
    (y : F.askU S reg step w i k=some o') : j=k :=
  (u_valid x).1.2.unique (u_valid y).1.2

end Almanac
end
end GSH.Mixed.Cold
