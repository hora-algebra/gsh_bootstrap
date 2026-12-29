module

public import GSH.Shelter.Mode

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {k left α Z e num step : Int} {t : S.tag}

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

variable {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

variable {cmd : Station.Calls p M V B K.n}
   {display : Int → Prop}


variable {live : Int → Prop} {u' v' v₂ a₀' qa y' δ₀ : Int}

/-- Test demanded by an unshifted extra receiver, on the actual
literal line and the delayed angular grid. -/
structure Covered (f : High.Line A) (screen : Grid) (j : Pitch π)
    (g : High.Line A) (r c₀ y : Int) (t : S.tag) : Prop where
  colors : N.sufficient j (r-c₀) (omitGroup π t) (C₀.label t).banned
  inspect : W.inspect (scene f g j.q r) (r-c₀) (history S screen c₀) t
  small : Short L.Q j.q g
  clear : W.shield (history S screen c₀) (r-c₀) y t small c₀

namespace Covered
variable {W} (ok : W.Covered f screen j g r c₀ y t)
include ok

theorem chart (a : Shared π.d o₀ (scene f g j.q r)) (s₀ : Short L.Q o₀.q o₀.phase) :
    W.shield (history S screen c₀) (r-c₀) y t s₀ (c₀-r) := by
  obtain ⟨s₁,q₀,p₀⟩ := transfer_short s₀ a.count a.period
  unfold shield
  rw [q₀,p₀]
  change W.shield _ _ _ _ (ok.small.shifted r) _
  unfold shield
  rw [ok.small.same,ok.small.move,show r+(c₀-r)=c₀ by omega]
  exact ok.clear

theorem verdict (a : Shared π.d o₀ (scene f g j.q r))
    (fair : o₀.extra=true → (S.F.info i).1≠.outer) :
    W.Review o₀ j screen r c₀ y i t opt := by
  refine ⟨fun high => False.elim (Int.not_lt.mpr ok.small.small high),?_⟩
  intro h s
  have e := ok.chart a s
  exact .inr ⟨fun _ => e.2.1.native,.inr ⟨fair h,_,W.aperture_true screen c₀ r,
    fun _ => ⟨W.shared_inspection a ok.inspect,e⟩⟩⟩

end Covered

theorem coveredAt
    {tuned : G.J} {veto : Int → Prop} {k : Int}
    (h : W.Local) (a : Digit S.F.N z)
    (cut : c₀=x+v) (left : S.F.L t v)
    (small : Short L.Q j.q g)
    (view : S.Far tuned (W.pool (scene f g j.q r) r x (piece S screen))
      veto f x z k role t v v y)
    (test : C₀.accepted small x z (W.bank (piece S screen) x z r)
      (fun h => h.banned=N.colorList j (r-(x+z))) t v v) :
    W.Covered f screen j g r c₀ y t := by
  have raw : Digit S.F.N v := by
    have s : 0<v ∧ 1000*v<S.F.N := S.B.leftShort left
    exact ⟨by omega,by omega⟩
  refine ⟨ordinary_marks t j cut left a h.halo test.2.1,
    W.intended raw cut (fun _ _ => rfl) view.clear,small,?_⟩
  apply W.raised small cut raw view.sum (a:=rfl) _ _ test
  · intro i _
    rw [history,show c₀+(i-c₀)=i by omega]
  · have := h.far;have := W.high;have := a.1;have := a.2;have := raw.1
    have := raw.2;have := view.sum;omega

end Circuit
end
end GSH.Terminal

