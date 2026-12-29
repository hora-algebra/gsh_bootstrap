module

public import GSH.Arrivals.Pay

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

/-- What an earlier unshifted right inspects. Its raw phased word is
represented relative to the break. This finite cut test is deliberately
slightly broader than a terminal hit. -/
def points (C₀ : Equipment S D L.Q) (π : Plan J H S.tag) (o : Survey A)
    (t : S.tag) (w : Int) :=
  L.Q<o.q ∧ cuts L o π.d w ∨
    ∃ s : Short L.Q o.q o.phase, 0≤ -w ∧ -w<o.q ∧
      (own C₀ t).atPhase s.typeOf (s.phase w)

theorem bounded_points (C₀ : Equipment S D L.Q) (π : Plan J H S.tag)
    (o : Survey A) (t : S.tag) :
    Mix.Small (points C₀ π o t) (bound L+1) := by
  unfold points
  apply Mix.Small.or
  · by_cases h : L.Q<o.q
    · exact (Terminal.list L o π.d h).implies (fun _ k => k.2)
    · exact Mix.Small.empty (fun _ k => h k.1)
  · apply Mix.Small.unique
    rintro w w' ⟨s,d,e,y⟩ ⟨s',d',e',y'⟩
    have h := s.detect (Prod.mk.inj (Option.some.inj (y.symm.trans y'))).2
    exact Period.band_unique h (by omega)

def unwrap (o : Survey A) (d : Int) (v : Int) :=
  ∃ t opt w, W.reg.book.decode d t opt ∧ points C₀ π o t w ∧
    v=w-d*W.step-d%W.reg.m t

theorem width_unwrap (o : Survey A) (d : Int) :
    Mix.Small (W.unwrap o d) (bound L+1) := by
  by_cases e : ∃ t opt, W.reg.book.decode d t opt
  · obtain ⟨t,opt,h⟩ := e
    apply ((bounded_points C₀ π o t).image (fun w => w-d*W.step-d%W.reg.m t)).implies
    rintro v ⟨t',opt',w,k,a,y⟩
    obtain ⟨rfl,rfl⟩ := W.reg.book.decode_unique h k
    exact ⟨w,a,y.symm⟩
  · exact Mix.Small.empty (by rintro v ⟨t,f,_,k,_⟩;exact e ⟨t,f,k⟩)

def pool (o : Survey A) (r x : Int) (trace : Int → Int) (v : Int) :=
  ∃ d, Wiring.centers S.F.N W.step x r d ∧ ∃ w, W.unwrap o d w ∧ trace (r+w)=v

theorem pool_cost (o : Survey A) (r x : Int) (trace : Int → Int) :
    Mix.Small (W.pool o r x trace) (2*(bound L+1)) := by
  exact (Wiring.two_centers W.long x r).bind
    (r:=fun d v => ∃ w, W.unwrap o d w ∧ trace (r+w)=v)
    (fun d _ => (W.width_unwrap o d).image (fun w => trace (r+w)))

end Circuit
end
end GSH.Terminal
