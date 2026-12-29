module

public import GSH.Setup.After

@[expose] public section

/-!
Early fields of §17.4. The exposure group and color and
the independent name used by the informed clock are present
even in the fine labels. The budget for independent spare
names is chosen before any microscopic period.
-/
set_option autoImplicit false
namespace GSH.Setup
open Mixed Mixed.PacketSpec Dispatch Pinning Pilot Orbit Tuning
open scoped Classical
noncomputable section
variable {A M V X E J B C : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {P : Config E K.n K.τ}

def quota (D : Beacon.Ports U n) := 100*(D.order.toNat+2)^3
def spares (D : Beacon.Ports U n) := 10*quota D+100

abbrev Group := Fin 8
abbrev Tint := Fin 1000
abbrev ListOf := Group → Fin 4 → Option Tint

structure Header (D : Beacon.Ports U n) (M V : Type) where
  call : Call p M V
  exposure : Group × Bool
  informed : Group × Tint
  banned : ListOf
  spare : Fin (spares D)

namespace Header

theorem listed (D : Beacon.Ports U n) (hm : Listed M) (hv : Listed V) :
    Listed (Header D M V) := by
  have li : Listed ListOf := Stages.listed_pi (Listed.fin _) (fun _ =>
    Stages.listed_pi (Listed.fin _) (fun _ => (Listed.fin _).opt))
  apply Stages.listed_inj ((Dispatch.listed p hm hv).prod (((Listed.fin 8).prod bools).prod
    (((Listed.fin 8).prod (Listed.fin 1000)).prod (li.prod (Listed.fin _)))))
    (fun j => (j.call,j.exposure,j.informed,j.banned,j.spare))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩;simp

def bare (D : Beacon.Ports U n) (c : Call p M V) : Header D M V :=
  ⟨c,(0,false),(0,0),fun _ _ => none,⟨0,by unfold spares;omega⟩⟩

theorem all (D : Beacon.Ports U n) (c : Call p M V) : ∃ j : Header D M V, j.call=c :=
  ⟨bare D c,rfl⟩

abbrev Ready (K : Service T p) (D : Beacon.Ports U n) :=
  Before K D (Header D M V) (quota D)

theorem ready (K : Service T p) (D : Beacon.Ports U n)
    (hv : Listed V) (b y d : Int) :
    ∃ R : Ready K D, b<R.b ∧ y<R.lamp.B ∧ d<R.stride :=
  Before.before K D (listed D ⟨_,K.mem⟩ hv) _ b y d

end Header
end
end GSH.Setup
