module

public import GSH.Pinning.Build
public import GSH.Mix.Spares

@[expose] public section

/-!
Physical separation across independent requests. For each index
and copy an arbitrary attempted lift and arithmetic offer can be
used. Injectivity follows by the nominal range, congruence of
lifts, and arithmetic uniqueness on a live left. Thus previously
chosen positions cost at most their literal neighborhood sizes.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse Mix.Budgets
variable {E A V : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {x y a b e f S : Int}

theorem same_lift (_pos : 0<S) (u : Digit S x) (v : Digit S y)
    (same : x+e*S=y+f*S) : x=y := by
  have r := congrArg (fun q => q%S) same
  simp only [Int.add_mul_emod_self_right,Int.emod_eq_of_lt u.1 u.2,
    Int.emod_eq_of_lt v.1 v.2] at r
  exact r

structure Attempt (B : Assembly P A k) (S : Int) (i : Fin P.copies) where
  t : B.F.Tag
  x : Int
  e : Int
  west : B.west t x
  name : B.G.copy t.1.1 t.1.2=i

namespace Attempt
variable {i i' : Fin P.copies}

def place (a : B.Attempt S i) := a.x+a.e*S

theorem injective {a : B.Attempt S i} {b : B.Attempt S i'}
    (lt : B.F.N≤S) (eq : a.place=b.place) : i=i' := by
  have v := B.F.left a.west.1
  have w := B.F.left b.west.1
  have e := same_lift (show 0<S by omega) (x:=a.x) (y:=b.x)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ eq
  have t := B.westUnique a.west.1 (e.symm ▸ b.west)
  rw [←a.name,←b.name,t]

def supply (lt : B.F.N≤S)
    (a : ∀ _ : V, ∀ i : Fin P.copies, B.Attempt S i)
    (bad : V → Fin P.copies → Prop) : Supply V (Fin P.copies) where
  pool := fun _ => List.finRange _
  lost := bad
  gap := fun v i => (a v i).place
  nodup := fun _ => Count.fin_nd _
  once := fun v _ _ _ _ _ _ => injective (a:=a v _) (b:=a v _) lt

theorem batch {a : ∀ _ : V, ∀ i : Fin P.copies, B.Attempt S i}
    (lt : B.F.N≤S)
    {d : Nat} (requests : List V) (bad : V → Fin P.copies → Prop)
    (bound : ∀ v, v∈requests → Mix.Small (bad v) d)
    (K : Nat) (room : d+requests.length*(4*K+1)<P.copies) :
    ∃ picks : List (V × Fin P.copies), picks.map Prod.fst=requests ∧
      (∀ q, q∈picks → ¬bad q.1 q.2) ∧ picks.Pairwise
        (fun q q' => safe K (a q.1 q.2).place (a q'.1 q'.2).place) := by
  obtain ⟨p,v,w,h⟩ := (supply lt a bad).choose K requests bound
    (fun _ _ => by simpa [supply])
  exact ⟨p,v,fun q hq => (w q hq).2,h⟩

end Attempt
end GSH.Pinning.Assembly

