module

public import GSH.Ledger.Forecast
public import GSH.Ages.Single

@[expose] public section

/-!
The platform joins a physical count scale to the payload
layout. Only C=W·order is needed; the comparison digits
and the number of pad turns may still be chosen later.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}
open Counter
variable {s : Counter.Scale} {f : Face} {ξ η n b q : Int} {d : Bool}

def fits (s : Counter.Scale) := s.W*L.sizes.order=s.C

def core (ok : L.fits s) : Counter.Core s := ⟨_,L.sizes.op,ok⟩

theorem divisor (ok : L.fits s) : s.W*L.sizes.B∣s.C := by
  rw [← show s.W*L.sizes.order=s.C from ok,Sizes.order,←Int.mul_assoc]
  exact Int.dvd_mul_right ..

theorem padFactor (ok : L.fits s) : s.W*L.sizes.B∣s.period :=
  Int.dvd_trans (L.divisor ok) s.residue

theorem age (ok : L.fits s) (x : L.Piece)
    (e : f.u=ξ+s.W*L.encode x+s.C*i) :
    ∃ j, f.age s=ξ+s.W*(L.form x).low L.sizes+j*(s.W*L.sizes.B) := by
  obtain ⟨v,k⟩ := L.divisor ok
  refine ⟨(L.form x).high L.sizes+v*(10+i+1000*f.a+1000*s.Q*f.pos s),?_⟩
  rw [Face.age,e,encode,Form.enc,Counter.Scale.step,s.gate.middle,k]
  grind

theorem ordinaryLeft (ok : L.fits s) {t : a.A} (l : L.Left (a.onA t) x)
    (e : f.u=Counter.Core.lower s false ξ (L.encode x) i) :
    ∃ j, f.age s=ξ+s.W*(L.lower x)+j*(s.W*L.sizes.B) := by
  obtain ⟨v,k⟩ := L.age (ξ:=ξ) (i:=i) ok x e
  have h : (L.form x).trunc=0 := l.trunc.trans (L.zero t)
  rw [Form.low,h,Int.mul_zero,Int.add_zero] at k
  exact ⟨v,k⟩

theorem zero_left {t : a.F} (l : L.Left (a.onF t) x) :
    L.lower x=0 := by
  have left := a.foreign l.tuple.1.1
  have e : block x.main 0=L.fixed.side false := funext left
  have k : x.aux=L.signals.side false := by
    funext j
    rcases j with ⟨i,g,h⟩
    exact L.panels.off l.tuple.2.1
      (fun v bad => False.elim (by rw [p.passive] at bad; contradiction)) i h
  have d : x.addr=0 := l.addr.trans (L.mark_idle (p.passive t))
  unfold lower form
  simp only [Form.base,Form.rest,e,k,d,L.fixed.endpoints,L.signals.endpoints,
      Bool.false_eq_true,↓reduceIte,Int.mul_zero,Int.zero_add]

theorem plainLeft (ok : L.fits s) {t : a.F} (l : L.Left (a.onF t) x)
    (e : f.u=Counter.Core.lower s true ξ (L.encode x) i) :
    ∃ j, f.age s=ξ-s.W+s.W*(L.pad (a.onF t)*L.sizes.N)+j*(s.W*L.sizes.B) := by
  obtain ⟨v,k⟩ := L.age (ξ:=ξ-s.W) (i:=i) ok x e
  have h : (L.form x).base L.sizes=0 := L.zero_left l
  have u : (L.form x).trunc=L.pad (a.onF t) := l.trunc
  rw [Form.low,h,u,Int.zero_add,Int.mul_comm L.sizes.N] at k
  exact ⟨v,k⟩

end Layout
end
end GSH.Ledger

