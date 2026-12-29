module

public import GSH.Mix.Orient

@[expose] public section

/-!
Cost on the intended diagonal (§§16.6,16.7). The earlier extra
agreement fixes the probe and all right contributions to the vetoes.
The simultaneous choice is ordered: phase and spare primary first,
then an address from the appropriate pool. The address may be part
of a concrete inner tag or an independent outer field.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Carry GSH.Mix.Shift GSH.Mix.Guards GSH.Mix.Addresses GSH.Mix.Rounding

variable {P T I M : Type} {a : Line} {p c α β d r : Int}
    {x y : Nat → Int} {B : Book T} {m : T → Int}
    {A : a.Guard P T I} {h : T} {j i : Nat}

namespace Contact
variable (u : a.Contact p c 0 x y α β)

structure Sound : Prop where
  agree : Angular.Matches a.D a.N u.mode (val a.c x a.m) (val a.c y a.m) α β
  extend : u.mode=1 → (a.grid u.z).extra=1
  canonical : Canonical a.c (fun i => x i + y i) a.m

theorem Sound.probe_eq {u : a.Contact p c 0 x y α β} (h : u.Sound) :
    a.probe c (val a.c y a.m) β=a.j p := by
  have s := (u.exact_at (unshifted a p) h.agree h.extend).2.2.2
  unfold j probe
  omega

theorem Sound.digit {u : a.Contact p c 0 x y α β} (h : u.Sound)
    (hi : i<a.m) : a.digits (a.t p) i=x i+y i := by
  apply (a.canonical (a.t p)).unique h.canonical _ i hi
  rw [a.t_val,(u.exact_at (unshifted a p) h.agree h.extend).2.1]
  have v := value_merge a.c [x,y] a.m
  simpa [merge] using v.symm

/-- The entire shift-register term at an intended diagonal uses the
same j as the mathematical term, for *every* tested relative count d. -/
theorem Sound.shift {u : a.Contact p c 0 x y α β} (h : u.Sound)
    (hi : i<a.m) (d : Int) :
    y i+a.digits (a.δ' (a.probe c (val a.c y a.m) β) (d*a.S)) i =
      a.terms p (d*a.S) i-x i := by
  rw [h.probe_eq,terms,h.digit hi]
  unfold δ' δ
  omega

end Contact

namespace Guard
variable (A : Guard a P T I)

theorem lost_address (u : a.Contact p c 0 x y α β) (trueTag : u.Sound)
    (address : ∀ i, x (A.index i)=A.addr.name h i)
    (bad : A.reject y β c d h) :
    A.addr.sparseSet (fun i => a.terms p (d*a.S) (A.index i)) h := by
  refine A.addr.lost ?_ bad
  intro i
  have l := trueTag.shift (A.addrSlots i).1 d
  rwa [address i] at l

theorem lost_phase (u : a.Contact p c 0 x y α β) (trueTag : u.Sound)
    (address : x A.q=Guards.phase A.U j) (bad : A.cancel y β c d) :
    Close (a.c.b A.q) (a.terms p (d*a.S) A.q-Guards.phase A.U j) 0 A.U := by
  unfold cancel at bad
  rwa [trueTag.shift A.phase,address] at bad

def BadA (times : Int → Prop) (p : Int) (h : T) :=
  ∃ d, times d ∧ A.addr.sparseSet (fun i => a.terms p (d*a.S) (A.index i)) h

def BadP (times : Int → Prop) (p : Int) (j : Nat) :=
  ∃ d, times d ∧ j<20 ∧
      Close (a.c.b A.q) (a.terms p (d*a.S) A.q-Guards.phase A.U j) 0 A.U

theorem address_cost {k : Nat} {times : Int → Prop}
    (bound : Small times 2) (space : A.addr.sparse k) :
    Small (A.BadA times p) (2*k) :=
  bound.bind (r:=fun d => A.addr.sparseSet
    (fun i => a.terms p (d*a.S) (A.index i))) (fun _ _ => space _)

theorem phase_cost {times : Int → Prop} (bound : Small times 2) :
    Small (A.BadP times p) 2 := by
  have few := bound.image (fun d => a.terms p (d*a.S) A.q)
  apply (Guards.phase_cost A.pos A.phaseWide few).implies
  rintro j ⟨d,hd,jb,near⟩
  exact ⟨_,⟨d,hd,rfl⟩,jb,near⟩

theorem choices {k n : Nat} {trial : Int → Prop} {cuts : T → Int → Prop}
    (B : Book T) (m : T → Int) (p r : Int) (read : Int → M)
    (spaces : A.addr.sparse k) (unique : ∀ h, Small (cuts h) 1)
    (pos : 0<a.S) (short : ∀ x y, trial x → trial y → x-y<a.S)
    (spares : List M) (nd : spares.Nodup) (many : 2<spares.length)
    (pool : Nat → M → List T)
    (rich : ∀ j s, j<20 → s∈spares → (pool j s).Nodup ∧
      2*k+n<(pool j s).length)
    (other : Nat → M → T → Prop) (few : ∀ j s, j<20 → s∈spares → Small (other j s) n) :
    ∃ j s h, j<20 ∧ s∈spares ∧ h∈pool j s ∧ ¬other j s h ∧
      ∀ c d, trial c → Near a.S (r-c) d →
        ¬a.Inspection B m cuts c d read s ∧
        ∀ x y α β (u : a.Contact p c 0 x y α β), u.Sound →
          x A.q=Guards.phase A.U j → (∀ i, x (A.index i)=A.addr.name h i) →
          ¬A.cancel y β c d ∧ ¬A.reject y β c d h := by
  let times := fun d => ∃ c, trial c ∧ Near a.S (r-c) d
  have bound : Small times 2 := by
    apply two_consecutive
    rintro u v ⟨b,bb,bu⟩ ⟨c,cc,cv⟩
    exact near_neighbor pos bu cv (by have := short _ _ cc bb;omega)
  obtain ⟨j,mem,goodP⟩ := (A.phase_cost (p:=p) bound).avoid
    (List.nodup_range (n:=20)) (by simp)
  have jb := List.mem_range.mp mem
  obtain ⟨s,hs,goodS⟩ := (sweep_cost a B m unique r read pos short).avoid nd many
  obtain ⟨clean,long⟩ := rich j s jb hs
  obtain ⟨h,hh,goodH⟩ :=
    ((A.address_cost (p:=p) bound spaces).or (few j s jb hs)).avoid clean long
  refine ⟨j,s,h,jb,hs,hh,fun no => goodH (.inr no),?_⟩
  intro c d actual near
  have tt : times d := ⟨c,actual,near⟩
  refine ⟨fun no => goodS ⟨c,d,actual,near,no⟩,?_⟩
  intro x y α β u yes atQ atI
  exact ⟨fun no => goodP ⟨d,tt,jb,A.lost_phase u yes atQ no⟩,
      fun no => goodH (.inl ⟨d,tt,A.lost_address u yes atI no⟩)⟩

end Guard
end GSH.Mix.Mixed.Line
