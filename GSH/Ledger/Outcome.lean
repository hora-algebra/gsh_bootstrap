module

public import GSH.Ledger.Movement

@[expose] public section

/-!
At a true support of a shifted offer, one relation in the
physical count covers agreements of every active tag and
the forced reading of a same-high disagreement.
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
variable {s : Counter.Scale} {f g : Face} {ξ η n b q z W Δ c₀ l₀ r₀ e χ p₀ a₀ s₀ : Int}
    {d : Driver L.sizes (q*s.W)}

theorem same_support (d : Driver L.sizes (q*s.W)) (ok : L.fits s)
    {t : a.A} (l : L.Left (a.onA t) x) (v : L.Right (a.onA t) y)
    (free : allowed (p:=p) t)
    (core : (n/s.W)%L.sizes.order=L.encode x+L.encode y)
    (w₀ : w=q*n+Δ+z*(q*s.period))
    (small : -(2*(q*s.W))≤q*(n%s.W)+Δ ∧ q*(n%s.W)+Δ≤2*(q*s.W)) :
    ∀ h, L.J (d.bank.read w) h ↔ L.known d t y (q*(n%s.W)+Δ) h := by
  obtain ⟨j,k⟩ := d.bank.count_form rfl (L.padFactor ok) w₀
  have c : (n/s.W)%d.bank.B=(L.form (L.add x y)).low L.sizes := by
    change (n/s.W)%L.sizes.B=_
    rw [←Int.emod_emod_of_dvd _ L.sizes.factor, core, ←L.total,encode,Form.enc,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (L.agreement l v).bot.1 (L.agreement l v).bot.2
  rw [c] at k
  exact L.observed d l v free k small

theorem translated (d : Driver L.sizes (q*s.W)) (ok : L.fits s)
    (w₀ : w=q*n+Δ+z*(q*s.period)) :
    d.bank.read w=d.bank.read (q*n+Δ) := by
  obtain ⟨j,e⟩ := L.padFactor ok
  rw [w₀,e]
  have m : z*(q*(s.W*L.sizes.B*j))=z*q*s.W*j*d.bank.B := by
    change _=z*q*s.W*j*L.sizes.B
    grind
  rw [m,d.bank.unchanged]

theorem distinct (d : Driver L.sizes (q*s.W)) (ok : L.fits s)
    {t u : a.A} {h : H} (different : t≠u)
    (first : p.target t=some h) (last : p.target u=some h)
    (l : L.Left (a.onA t) x) (v : L.Right (a.onA u) y)
    (clear : ¬L.banned (a.onA u) y)
    (u₀ : f.u=Counter.Core.lower s false ξ (L.encode x) i)
    (v₀ : g.u=Counter.Core.upper s false η (L.encode y) j)
    (sum : n=f.sum s g b) (w₀ : w=q*n+Δ+z*(q*s.period))
    (small : -(3*(q*s.W))≤q*(ξ+η)+Δ ∧ q*(ξ+η)+Δ≤3*(q*s.W)) :
    L.J (d.bank.read w) h := by
  obtain ⟨m,r⟩ := L.ordinaryLeft ok l u₀
  obtain ⟨k,e⟩ := L.age (ξ:=η) (i:=j) ok y v₀
  obtain ⟨j₀,f₀⟩ := L.padFactor ok
  have s₀ : n=ξ+η+s.W*(L.lower x+L.lower y+y.trunc*d.bank.N)+
      (m+k+b*j₀)*(s.W*d.bank.B) := by
    rw [sum,Face.sum,r,e,f₀,Form.low]
    change _=ξ+η+s.W*(L.lower x+(L.form y).base L.sizes+
      (L.form y).trunc*L.sizes.N)+(m+k+b*j₀)*(s.W*L.sizes.B)
    grind
  rw [L.translated d ok w₀]
  apply L.from_active different first last l v clear
  have h₁ := d.bank.informed_pair (n:=n) (t:=Δ) (w:=q*n+Δ) rfl rfl s₀
    (L.left_range l).base (L.right_range v.1).base (L.right_range v.1).trunc small
  exact tolerance h₁.symm

end Layout
end
end GSH.Ledger

