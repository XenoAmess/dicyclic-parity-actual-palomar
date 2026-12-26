module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
end Base
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
end Lattice
end Dicyclic.Inversion
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x
variable {H K U V T : A → Prop}
variable {f : A → A}
variable {U' V' : A → Prop}
end Dicyclic.Flags
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
variable {k : Nat} [NeZero k]
namespace TwoFactors
end TwoFactors
end Dicyclic.Types
namespace Dicyclic.PSOS
end Dicyclic.PSOS
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
variable {x : A} {m : Nat}
end
end Dicyclic.OrderTypes
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]
def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t
def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)
end Dicyclic.Newton
namespace Dicyclic.Cancellation
end Dicyclic.Cancellation
namespace Dicyclic.Bounds
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
end Dicyclic.Bounds
namespace Dicyclic.Mixed
end Dicyclic.Mixed
namespace Dicyclic.Mixed
end Dicyclic.Mixed
namespace Dicyclic.Tails
def q (n : Nat) : Rat := (1/2 : Rat)^n
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
def recip (a : Nat) := (P a)⁻¹
def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n
def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n
def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f
def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
variable {α : Type}
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1
namespace Params
variable (p : Params)
def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance
def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
end Params
namespace Params
variable (p : Params)
end Params
open Dicyclic.Bounds
open Dicyclic.Bounds Dicyclic.Mixed
open Dicyclic.Bounds
open Dicyclic.Mixed
open Dicyclic.Mixed Dicyclic.Bounds
open Dicyclic.Mixed
end Dicyclic.Tails
namespace Dicyclic.Spectral
end Dicyclic.Spectral
namespace Dicyclic.Variation
open Dicyclic.Tails
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e
def ratio (i j : Nat) := P i * recip j
def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := 0 ≤ B p n i ∧ 0 ≤ B p n u ∧ (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧ C p n j ≤ r p n ∧ C p n v ≤ r p n
instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance
def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) := (C p n j - m p - p.h j v t).toNat
def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := ratio n (B p n i).toNat * (ratio n (B p n u).toNat * (ratio (C p n j).toNat (residual p n j v t) * ratio (C p n v).toNat (residual p n v j t)))
def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t => if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0
def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t
def finiteMean (p : Params) (n : Nat) (g : Kernel) := box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)
def limitCut (p : Params) (f : Kernel) (y : Rat) := ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧ y*b < box L (weightTest p.mass f)
def Within (cut : Rat → Prop) (x e : Rat) := (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)
def piTerm (d t : Nat) := q (t*(t+d)) * (recip t * recip (t+d))
end Dicyclic.Variation
namespace Dicyclic.MatrixHit
open Classical
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n
def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)
def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c
def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2
def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y
def matrices (r : Nat) : (c : Nat) → (Mat r c → Nat) → Nat
  | 0, f => f ()
  | c+1, f => vectors r (fun u => matrices r c (fun m => f (u,m)))
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
open Dicyclic.Tails Dicyclic.Variation
def prob (r c : Nat) (E : Mat r c → Prop) : Rat := (matrices r c (fun m => if E m then 1 else 0) : Rat) / ((2^(r*c) : Nat) : Rat)
end
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
def kerSize (r c : Nat) (M : Mat r c) : Nat := vectors c (fun x => if act r c M x = zero r then 1 else 0)
end
end Dicyclic.MatrixHit
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) := Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size
end
end Dicyclic.Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def rangeTwo (x : A) := dbl (fun _ => True) x
end
end Dicyclic.Flags
namespace Dicyclic.CyclicLimits
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2
omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by sorry
def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj
abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)
def OfType (B : Type) [IntModule B] (n m : Nat) := ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧ ∀ a b, f (a+b) = f a + f b
end
end Dicyclic.CyclicLimits
namespace Dicyclic.InternalBounds
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
variable {n m r b c : Nat}
def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)
variable {A B : Type} [IntModule A] [IntModule B]
variable {d : Domain A}
variable {z : A}
def pairProbability (z : A) (F : Family A) : Rat := (pairs z F : Rat) / ((F (fun _ => 1) ^ 2 : Nat) : Rat)
end
end Dicyclic.InternalBounds
namespace Dicyclic.Cover
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A B C : Type} [IntModule A] [IntModule B] [IntModule C] {z : A}
variable {r n m i b c : Nat}
abbrev Free (r : Nat) := Fin r → Fin 4
def freeDomain (r : Nat) := vectors (finDom 4) r
def residue (a : Fin 4) := Fin.ofNat 2 a.val
def reduce (n m : Nat) (v : Free (n+m)) : Coordinates n m := (fun i => v (i.castAdd m), fun j => residue (v (j.natAdd n)))
theorem reduce_onto (n m : Nat) : Function.Surjective (reduce n m) := by sorry
theorem reduce_add (x y : Free (n+m)) : reduce n m (x+y) = reduce n m x+reduce n m y := by sorry
structure Onto (A B : Type) [IntModule A] [IntModule B] where
  map : A → B
  adds : ∀ a b, map (a+b) = map a + map b
  surj : Function.Surjective map
namespace Onto
variable (q : Onto A B)
theorem zero : q.map 0 = 0 := by sorry
theorem neg (x : A) : q.map (-x) = -q.map x := by sorry
def andThen (p : Onto B C) : Onto A C where
  map x := p.map (q.map x)
  adds x y := by rw [q.adds,p.adds]
  surj c := by
    obtain ⟨b,rfl⟩ := p.surj c
    obtain ⟨a,rfl⟩ := q.surj b
    exact ⟨a,rfl⟩
def kernel : Point A :=
  ⟨fun x => q.map x = 0,⟨q.zero,by
    intro a b ha hb
    rw [q.adds,ha,hb,AddCommMonoid.zero_add],by
    intro a ha
    rw [q.neg,ha,AddCommGroup.neg_zero]⟩⟩
end Onto
def naturalCover (n m : Nat) : Onto (Free (n+m)) (Coordinates n m) := ⟨reduce n m,reduce_add,reduce_onto n m⟩
def E0 (n m : Nat) := (naturalCover n m).kernel
def projection (h : OfType B n m) : Onto (Free (n+m)) B := (naturalCover n m).andThen ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩
def liftedBase (p : Projection z B) (h : OfType B n m) (H : A × Bool → Prop) (x : Free (n+m)) := p.image (trace H) ((projection h).map x)
def allowed (K : Point A) (H : A → Prop) := Base H ∧ ∀ a, K.val a → H a
def defect (E : Domain B) (s t : Point B) := Nat.log2 (sz (spaces E (Types.join s t)) rangeTwo)
def codim (F : Domain (Free r)) (U V : Free r → Prop) := r - Nat.log2 (sz F (soc (SumMem U V)))
def sample (F : Domain (Free (n+m))) (f : (Free (n+m) → Prop) → Nat) := (predicates F).sum fun H => if allowed (E0 n m) H then F.card / sz F H * f H else 0
def moment (F : Domain (Free (n+m))) (f : Nat → Nat) := sample F fun H => sample F fun K => f (codim F H K)
end
end Dicyclic.Cover
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.RelativeFlags
end Dicyclic.RelativeFlags
namespace Dicyclic.KernelFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {U S T : A → Prop} {m n r c b : Nat}
def unitDomain : Domain Unit := ⟨[()],by simp,fun u => by cases u; simp⟩
def boolDomain : Domain Bool := ⟨[false,true],by decide,fun u => by cases u <;> simp⟩
def vecDomain : (n : Nat) → Domain (V n)
  | 0 => unitDomain
  | n+1 => prodDomain boolDomain (vecDomain n)
def matDomain (r : Nat) : (c : Nat) → Domain (Mat r c)
  | 0 => unitDomain
  | c+1 => prodDomain (vecDomain r) (matDomain r c)
namespace Basis
end Basis
end
end Dicyclic.KernelFlags
namespace Dicyclic.GaussianProducts
end Dicyclic.GaussianProducts
namespace Dicyclic.MomentLaw
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton
def point (n k : Nat) : Rat := if n = k then 1 else 0
structure Law where
  radius : Nat
  w : Nat → Rat
  positive : ∀ i, 0 ≤ w i
namespace Law
variable (μ : Law)
def E (f : Nat → Rat) := sum (unsigned μ.radius) (fun i => μ.w i * f i)
def M (t : Nat) := μ.E (fun i => g i t)
def prob (k : Nat) := μ.E (fun i => point i k)
end Law
def Together (f h : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε
def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)
def Growth (μ : Nat → Law) := ∃ (K : Rat) (D : Nat), 0 < K ∧ ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))
def cut (v : Nat → Rat) (x : Rat) := ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n
def Regular (f : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε
end Dicyclic.MomentLaw
namespace Dicyclic.IntersectionLimit
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentLaw
def H (x : Int) (j : Nat) := j + x.toNat
variable {n a b j L N : Nat} {x : Int}
variable {n a b j L N : Nat} {x : Int}
variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}
def limitSum (x : Int) (f : Nat → Rat) (L : Nat) := P L * sum (unsigned L) (fun j => piTerm x.natAbs j * f (H x j))
variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}
variable {n a b j L N M : Nat} {x : Int} {f : Nat → Rat}
variable {r A B : Nat → Nat}
variable {n a b L N : Nat} {x : Int} {f : Nat → Rat} {r A B : Nat → Nat}
def powerTest (t h : Nat) : Rat := q (t*h)
def R (x : Int) (t : Nat) := limitSum x (powerTest t)
end Dicyclic.IntersectionLimit
namespace Dicyclic.MomentWeights
open Dicyclic.Tails Dicyclic.MomentLaw
def Q (z : Int) : Rat := q z.toNat / q (-z).toNat
def D (m t : Nat) (x : Int) (a : Nat) : Int := x*x + (2-(m:Int)-t)*x + ((m:Int)-2)*t + 2*((a:Int)*a+(x+1-m)*a)
abbrev Entry := Int → Nat → Int → Nat → Rat
def pair (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) : Rat := Q ((D m t x a + D m t y b)/2) * (recip a * recip b)
def Parity (s t : Nat) (x y : Int) := (x-(t:Int)) % 2 = s ∧ (y-(t:Int)) % 2 = s
instance (s t : Nat) (x y : Int) : Decidable (Parity s t x y) := by unfold Parity; infer_instance
def cube (L : Nat) (f : Entry) := sum (signed L) fun x => sum (unsigned L) fun a => sum (signed L) fun y => sum (unsigned L) fun b => f x a y b
def restricted (s t : Nat) (f : Entry) : Entry := fun x a y b => if Parity s t x y then f x a y b else 0
end Dicyclic.MomentWeights
namespace Dicyclic.OffsetShift
end Dicyclic.OffsetShift
namespace Dicyclic.SignedTest
end Dicyclic.SignedTest
namespace Dicyclic.FlagMoments
end Dicyclic.FlagMoments
namespace Dicyclic.MomentTail
open Dicyclic.InternalBounds Dicyclic.Flags
def cellT (n m t a b : Nat) := if a ≤ n-t ∧ b ≤ m+a then gauss (n-t) a * gauss (m+a) b * 2^(b*(n-a)+(n+m-b)+(n-a)) else 0
def count (n m t : Nat) := if t ≤ n then totalTo (fun a => totalTo (cellT n m t a) (n+m)) n else 0
def denom (n m : Nat) : Rat := ((count n m 0 * count n m 0 : Nat) : Rat)
open MomentLaw
end Dicyclic.MomentTail
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {X Y X' Y' : Type}
def both (p : X → Prop) (q : Y → Prop) (a : X × Y) := p a.1 ∧ q a.2
def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)
def pmf (r c j : Nat) := MatrixHit.prob r c (fun M => nullity r c M = j)
open Dicyclic.InternalBounds Dicyclic.MomentLaw
def average (r m t : Nat) (x : Int) (L : Nat) := sum (unsigned m) (fun j => pmf r m j * (q (t*j) * IntersectionLimit.R (x-j) t L))
variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}
def lower (d : Domain A) (U : A → Prop) (b : Nat) := subs d (fun x => x=0) U (2^b)
end
end Dicyclic.NullLaw
namespace Dicyclic.MarkedWeights
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open Dicyclic.FlagMoments Dicyclic.MomentTail
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {d : Domain A}
variable {S E H K V : A → Prop} {n m t a b : Nat}
structure Ambient (d : Domain A) (E : A → Prop) (n m : Nat) : Prop where
  four : ∀ x : A, W (x+x)
  onto : ∀ z : A, W z → ∃ x, x+x=z
  rank : sz d W = 2^(m+n)
  forced : Base E
  incl : ∀ x, E x → W x
  dim : sz d E = 2^m
def eligible (E H : A → Prop) := Base H ∧ ∀ x, E x → H x
def w (d : Domain A) (E H : A → Prop) := if eligible E H then d.card / sz d H else 0
def X (d : Domain A) (r : Nat) (H K : A → Prop) := r - Nat.log2 (sz d (soc (SumMem H K)))
def weighted (d : Domain A) (E : A → Prop) (f : (A → Prop) → (A → Prop) → Nat) := (predicates d).sum (fun H => (predicates d).sum (fun K => w d E H * w d E K * f H K))
def block (d : Domain A) (E : A → Prop) (r i : Nat) := weighted d E (fun H K => if i=X d r H K then 1 else 0)
def normalizer (d : Domain A) (E : A → Prop) := (predicates d).sum (w d E) * (predicates d).sum (w d E)
def law (d : Domain A) (E : A → Prop) (r : Nat) : MomentLaw.Law where
  radius := r
  w i := (block d E r i : Rat) * ((normalizer d E:Rat))⁻¹
  positive := fun _ => Rat.mul_nonneg Rat.natCast_nonneg
    (by cases h : normalizer d E with
        | zero => rw [Rat.natCast_ofNat,Rat.inv_zero];exact Rat.le_refl
        | succ x => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))
end
end Dicyclic.MarkedWeights
namespace Dicyclic.ActualLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.OrderTypes Dicyclic.Cover Dicyclic.MarkedWeights Dicyclic.Tails
open scoped Classical
noncomputable section
theorem ambient (n m : Nat) : Ambient (freeDomain (n+m)) (E0 n m).val n m := by sorry
def law (n m : Nat) := MarkedWeights.law (freeDomain (n+m)) (E0 n m).val (m+n)
theorem normalized (n m : Nat) : sum (unsigned (m+n)) (law n m).w = 1 := by sorry
theorem sample_eq (n m : Nat) (f : (Free (n+m) → Prop) → Nat) : sample (n:=n) (m:=m) (freeDomain (n+m)) f = (predicates (freeDomain (n+m))).sum (fun H => w (freeDomain (n+m)) (E0 n m).val H * f H) := by sorry
theorem weighted_eq (n m : Nat) (f : Nat → Nat) : weighted (freeDomain (n+m)) (E0 n m).val (fun H K => f (X (freeDomain (n+m)) (m+n) H K)) = Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) f := by sorry
theorem normalizer_eq (n m : Nat) : normalizer (freeDomain (n+m)) (E0 n m).val = Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) (fun _ => 1) := by sorry
theorem expect (n m : Nat) (f : Nat → Nat) : (law n m).E (fun x => (f x:Rat)) = (Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) f:Rat) / (Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) (fun _ => 1):Rat) := by sorry
variable {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat}
theorem external_test (p : Projection z B) (h : OfType B n m) (E : Domain B) (f : Nat → Nat) : (law n m).E (fun x => (f x:Rat)) = ((presentation E).outside p (fun H => (presentation E).outside p (fun K => f (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)))):Rat) / (((Presentation.E (model E))^2 : Nat) : Rat) := by sorry
theorem quotient_test (p : Projection z B) (h : OfType B n m) (E : Domain B) (f : Nat → Nat) : (law n m).E (fun x => (f x:Rat)) = ((points E).sum (fun s => (points E).sum (fun t => (spaces E s).card * (spaces E t).card * f (defect E s t))) : Rat) / (((Presentation.E (model E))^2 : Nat) : Rat) := by sorry
theorem external_q (p : Projection z B) (h : OfType B n m) (E : Domain B) : pairProbability z ((presentation E).outside p) = (law n m).E q := by sorry
end
end Dicyclic.ActualLaw
namespace Dicyclic.MomentDom
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights
variable {C : Rat} {f g : Entry} {L J : Nat}
variable {f g : Nat → Entry} {C D : Rat} {R : Nat → Nat}
def Diverges (R : Nat → Nat) := ∀ L, ∃ N, ∀ i, N ≤ i → L ≤ R i
end Dicyclic.MomentDom
namespace Dicyclic.MomentFinite
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.GaussianProducts Dicyclic.MomentTail Dicyclic.MomentDom
def low (n m t : Nat) (x : Int) := ((x-(t:Int)+n+m)/2).toNat
def free (n m t : Nat) (x : Int) (a : Nat) := low n m t x+a-m
variable {n m t s a b : Nat} {x y : Int}
variable {n m t s a b : Nat} {x y : Int}
def prefactor (m t : Nat) : Rat := Q ((t:Int)*(t-(m:Int))) * recip t
abbrev Condition := Nat → Nat → Nat → Nat → Rat
def raw (n m t : Nat) (F : Condition) := sum (unsigned n) fun g => sum (unsigned (n+m)) fun b => sum (unsigned n) fun g' => sum (unsigned (n+m)) fun b' => ((Flags.gauss n t * cellT n m t g b * cellT n m t g' b' : Nat) : Rat) * F g b g' b'
def atOffset (n m t : Nat) (F : Condition) : Entry := fun x a y b => F (free n m t x a) (low n m t x) (free n m t y b) (low n m t y)
def conditional (F : Condition) := ∀ g b g' b', 0 ≤ F g b g' b' ∧ F g b g' b' ≤ 1
def Converges (r : Nat → Nat) (m s t : Nat) (F : Nat → Condition) (target : Nat → Entry) := ∀ x a y b, Parity s t x y → Together (fun i => atOffset (r i) m t (F i) x a y b) (fun i => target i x a y b)
end Dicyclic.MomentFinite
namespace Dicyclic.MomentReindex
end Dicyclic.MomentReindex
namespace Dicyclic.MomentTransfer
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentReindex
def weighted (m s t : Nat) (g : Entry) := restricted s t (fun x a y b => pair m t x a y b * g x a y b)
variable {r : Nat → Nat} {m s t : Nat} {F : Nat → Condition} {G : Nat → Entry}
variable {r : Nat → Nat} {m s t : Nat} {F : Nat → Condition} {G : Nat → Entry}
end Dicyclic.MomentTransfer
namespace Dicyclic.MomentSeries
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentTransfer Dicyclic.NullLaw
noncomputable section
def target (m t L : Nat) : Entry := fun x a y b => average (a+b) m t ((x+y)/2) L
def top (m s t L : Nat) := cube L (weighted m s t (target m t L))
def bottom (m s L : Nat) := cube L (restricted s 0 (pair m 0))
def quotient (m s t L : Nat) := prefactor m t * top m s t L / bottom m s L
end
end Dicyclic.MomentSeries
namespace Dicyclic.MomentLimit
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentTransfer Dicyclic.MomentSeries
variable {a b c d : Nat → Rat}
variable {m s t : Nat}
variable {r : Nat → Nat} {F : Nat → Condition}
open MomentReindex MomentTail
structure Samples (μ : Nat → Law) (r : Nat → Nat) (m s : Nat) : Prop where
  parity : ∀ i, (r i+m)%2=s
  growth : Diverges r
  decomposition : ∀ t, ∃ F : Nat → Condition,
      (∀ i, (μ i).M t = raw (r i) m t (F i) / denom (r i) m) ∧
      (∀ i, conditional (F i)) ∧ Converges r m s t F (target m t)
variable {μ ν : Nat → Law} {r r' : Nat → Nat} {m s s' : Nat}
end Dicyclic.MomentLimit
namespace Dicyclic.NullMoments
end Dicyclic.NullMoments
namespace Dicyclic.NullTransform
end Dicyclic.NullTransform
namespace Dicyclic.ParityMatch
end Dicyclic.ParityMatch
namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}
namespace Target
end Target
def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)
def loss (M : Mat k j) := k - (imageSize M).log2
end
end Dicyclic.LiftMaps
namespace Dicyclic.KernelLaw
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw
open Dicyclic.Tails Dicyclic.Variation
open scoped Classical
noncomputable section
variable {X Y : Type} {A : Type} [IntModule A] {S U T P P' : A → Prop}
variable {b b' c c' m n r j k : Nat}
def rs (d : Domain X) := sum d.items
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) := rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)
def UnitTest (f : Nat → Rat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def lastMap (f : Nat → Rat) (k j : Nat) := avg (matDomain k j) (fun _ => True) (fun N => f (loss N))
def experiment (f : Nat → Rat) (k l c : Nat) := avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))
def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t => experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)
def fixed (d : Domain A) (P P' : A → Prop) (b b' k : Nat) (f : Nat → Rat) := avg (prodDomain (predicates d) (predicates d)) (both (lower d P b) (lower d P' b')) (fun z => lastMap f k (sz d (Flags.meet z.1 z.2)).log2)
end
end Dicyclic.KernelLaw
namespace Dicyclic.TestLimit
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentLimit Dicyclic.KernelLaw Dicyclic.MomentReindex
theorem first_ge (i : Nat) : (2:Rat)^i ≤ Newton.g (i+1) 1 := by sorry
theorem large (L i : Nat) (hi : L < i) : 1 ≤ (Newton.g i 1 : Rat) * q L := by sorry
def part (μ : Law) (L : Nat) (f : Nat → Rat) := sum (unsigned L) (fun k => μ.prob k * f k)
theorem part_eq (μ : Law) (L : Nat) (f : Nat → Rat) : part μ L f = μ.E (fun k => if k ≤ L then f k else 0) := by sorry
theorem tail (μ : Law) (L : Nat) {f : Nat → Rat} (hf : UnitTest f) : Close (μ.E f) (part μ L f) (μ.M 1*q L) := by sorry
variable {μ ν : Nat → Law}
theorem truncate (h : MomentLaw.Growth μ) (ε : Rat) (he : 0 < ε) : ∃ L, ∀ J, L ≤ J → ∀ i f, UnitTest f → Close ((μ i).E f) (part (μ i) J f) ε := by sorry
theorem uniform_part (h : ∀ k, Together (fun i => (μ i).prob k) (fun i => (ν i).prob k)) (L : Nat) (ε : Rat) (he : 0 < ε) : ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close (part (μ i) L f) (part (ν i) L f) ε := by sorry
theorem uniform (ha : MomentLaw.Growth μ) (hb : MomentLaw.Growth ν) (h : ∀ k, Together (fun i => (μ i).prob k) (fun i => (ν i).prob k)) (ε : Rat) (he : 0 < ε) : ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close ((μ i).E f) ((ν i).E f) ε := by sorry
variable {μ ν : Nat → Law} {r r' : Nat → Nat} {m s d : Nat}
theorem regular (p : Samples μ r m s) {f : Nat → Rat} (hf : UnitTest f) : Regular (fun i => (μ i).E f) := by sorry
theorem odd_uniform (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1) (ε : Rat) (he : 0 < ε) : ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close ((μ i).E f) ((ν i).E f) ε := by sorry
theorem odd_test (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1) {f : Nat → Rat} (hf : UnitTest f) : Together (fun i => (μ i).E f) (fun i => (ν i).E f) := by sorry
theorem odd_cut (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1) {f : Nat → Rat} (hf : UnitTest f) : cut (fun i => (μ i).E f) = cut (fun i => (ν i).E f) := by sorry
end Dicyclic.TestLimit
namespace Dicyclic.FlagScale
end Dicyclic.FlagScale
namespace Dicyclic.FlagLaw
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw Dicyclic.KernelLaw
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.FlagScale
open scoped Classical
noncomputable section
variable {X A : Type} [IntModule A] {H K U V E P P' : A → Prop}
variable {b b' c c' l k h : Nat}
abbrev Pair (A : Type) := (A → Prop) × (A → Prop)
def pairsOf (d : Domain A) := prodDomain (predicates d) (predicates d)
def upper (d : Domain A) (E : A → Prop) (c : Nat) := subs d E W (2^c)
def upperPair (d : Domain A) (E : A → Prop) (c c' l : Nat) (z : Pair A) := upper d E c z.1 ∧ upper d E c' z.2 ∧ sz d (Flags.meet z.1 z.2) = 2^l
def outerAvg (d : Domain A) (E : A → Prop) (b c b' c' l k : Nat) (f : Nat → Rat) := avg (pairsOf d) (upperPair d E c c' l) (fun z => fixed d z.1 z.2 b b' k f)
def corrected (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) (f : Nat → Rat) : Kernel := fun i j u v t => outerAvg d E (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat (p.cols j v t) (p.k j v t) f
variable {n m : Nat}
end
end Dicyclic.FlagLaw
namespace Dicyclic.FlagBox
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Cover Dicyclic.KernelLaw
open Dicyclic.InternalBounds
open Dicyclic.FlagLaw Dicyclic.FlagScale Dicyclic.NullLaw
open scoped Classical
noncomputable section
variable {X A T : Type} [IntModule A] [IntModule T] {z : A} {p : Params} {n : Nat}
def actual (p : Params) (n : Nat) (f : Nat → Rat) := corrected p n (freeDomain (r p n)) (E0 n (m p)).val f
end
end Dicyclic.FlagBox
namespace Dicyclic.ProjectedLaw
end Dicyclic.ProjectedLaw
namespace Dicyclic.FlagPairs
end Dicyclic.FlagPairs
namespace Dicyclic.FlagPairs
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.Cover Dicyclic.MomentLaw Dicyclic.MomentLimit
open Dicyclic.Tails Dicyclic.Variation
open Dicyclic.CyclicLimits Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {R R' : Nat → Nat} {s m n : Nat}
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
theorem samples_free (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) : Samples (fun i => ActualLaw.law (R i) m) R m s := by sorry
theorem gaussian_limit (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) (t : Nat) : Regular (fun i => (ActualLaw.law (R i) m).M t) ∧ cut (fun i => (ActualLaw.law (R i) m).M t) = cut (MomentSeries.quotient m s t) := by sorry
theorem parity_moments (hm : m = 2*n+1) (hs : ∀ i, (R i+m)%2=0) (hs' : ∀ i, (R' i+m)%2=1) (hd : MomentDom.Diverges R) (hd' : MomentDom.Diverges R') : Matched (fun i => ActualLaw.law (R i) m) (fun i => ActualLaw.law (R' i) m) := by sorry
theorem parity_laws (hm : m = 2*n+1) (hs : ∀ i, (R i+m)%2=0) (hs' : ∀ i, (R' i+m)%2=1) (hd : MomentDom.Diverges R) (hd' : MomentDom.Diverges R') (k : Nat) : Regular (fun i => (ActualLaw.law (R i) m).prob k) ∧ Regular (fun i => (ActualLaw.law (R' i) m).prob k) ∧ cut (fun i => (ActualLaw.law (R i) m).prob k) = cut (fun i => (ActualLaw.law (R' i) m).prob k) := by sorry
def exterior (p : Projection z B) (h : OfType B n m) (E : Domain B) (k : Nat) := ((presentation E).outside p (fun H => (presentation E).outside p (fun K => if codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K) = k then 1 else 0)) : Rat) / (((Presentation.E (model E))^2 : Nat) : Rat)
theorem exterior_point (p : Projection z B) (h : OfType B n m) (E : Domain B) (k : Nat) : exterior p h E k = (ActualLaw.law n m).prob k := by sorry
theorem opposite (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) : ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → (i+m)%2=0 → (j+m)%2=1 → ∀ f, KernelLaw.UnitTest f → Close ((ActualLaw.law i m).E f) ((ActualLaw.law j m).E f) ε := by sorry
theorem all_ranks (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) : ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → ∀ f, KernelLaw.UnitTest f → Close ((ActualLaw.law i m).E f) ((ActualLaw.law j m).E f) ε := by sorry
def eventProbability (p : Projection z B) (h : OfType B n m) (E : Domain B) (P : Nat → Prop) := ((presentation E).outside p (fun H => (presentation E).outside p (fun K => if P (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)) then 1 else 0)) : Rat) / (((Presentation.E (model E))^2 : Nat) : Rat)
def eventTest (P : Nat → Prop) (x : Nat) : Rat := if P x then 1 else 0
theorem event_unit (P : Nat → Prop) : KernelLaw.UnitTest (eventTest P) := by sorry
theorem event_eq (p : Projection z B) (h : OfType B n m) (E : Domain B) (P : Nat → Prop) : eventProbability p h E P = (ActualLaw.law n m).E (eventTest P) := by sorry
theorem exterior_uniform (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) : ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → ∀ {A B C D : Type} [IntModule A] [IntModule B] [IntModule C] [IntModule D] {z : A} {w : C} (p : Projection z B) (p' : Projection w D) (h : OfType B i m) (h' : OfType D j m) (E : Domain B) (E' : Domain D) (P : Nat → Prop), Close (eventProbability p h E P) (eventProbability p' h' E' P) ε := by sorry
theorem exterior_success (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) : ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → ∀ {A B C D : Type} [IntModule A] [IntModule B] [IntModule C] [IntModule D] {z : A} {w : C} (p : Projection z B) (p' : Projection w D) (_ : OfType B i m) (_ : OfType D j m) (E : Domain B) (E' : Domain D), Close (pairProbability z ((presentation E).outside p)) (pairProbability w ((presentation E').outside p')) ε := by sorry
def exteriorMoment (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) := ((presentation E).outside p (fun H => (presentation E).outside p (fun K => Flags.gauss (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)) t)) : Rat) / (((Presentation.E (model E))^2 : Nat) : Rat)
theorem exterior_moment_eq (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) : exteriorMoment p h E t = (ActualLaw.law n m).M t := by sorry
theorem exterior_limit {A B : Nat → Type} [∀ i, IntModule (A i)] [∀ i, IntModule (B i)] {z : ∀ i, A i} (p : ∀ i, Projection (z i) (B i)) (h : ∀ i, OfType (B i) (R i) m) (E : ∀ i, Domain (B i)) (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) (t : Nat) : Regular (fun i => exteriorMoment (p i) (h i) (E i) t) ∧ cut (fun i => exteriorMoment (p i) (h i) (E i) t) = cut (MomentSeries.quotient m s t) := by sorry
theorem exterior_bound (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) : exteriorMoment p h E t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) := by sorry
end
end Dicyclic.FlagPairs
namespace Dicyclic.ActualTests
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.KernelLaw Dicyclic.ActualLaw Dicyclic.FlagBox
theorem rat_clear {x : Rat} (hx : 0 ≤ x) : (x.num.toNat:Rat) = (x.den:Rat)*x := by sorry
theorem clear {f : Nat → Rat} (hf : UnitTest f) (n : Nat) : ∃ (a : Nat) (g : Nat → Nat), 0 < a ∧ ∀ x, x ≤ n → (g x:Rat) = (a:Rat)*f x := by sorry
theorem expectation {n : Nat} {p : Params} (hp : r p n % 2 = p.s) {f : Nat → Rat} (hf : UnitTest f) : (law n (m p)).E f = finiteMean p n (actual p n f) := by sorry
def parameters (s m : Nat) : Params := ⟨s%2,m%2,m/2,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1)),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))⟩
theorem mult (s b : Nat) : m (parameters s b) = b := by sorry
theorem sign {s : Nat} (hs : s ≤ 1) (b : Nat) : (parameters s b).s = s := by sorry
theorem parity (n b : Nat) : r (parameters ((n+b)%2) b) n %2 = (parameters ((n+b)%2) b).s := by sorry
def event (s m : Nat) (f : Nat → Rat) := limitCut (parameters s m) (trial (parameters s m) f)
def error (n : Nat) : Rat := 14872398004224*q (n/2)
theorem tv {n : Nat} (hn : 2 ≤ n) (b : Nat) {f : Nat → Rat} (hf : UnitTest f) : Within (event ((n+b)%2) b f) ((law n b).E f) (error n) := by sorry
theorem decay {K ε : Rat} (hK : 0 ≤ K) (he : 0 < ε) : ∃ N, ∀ n, N ≤ n → K*q (n/2) < ε := by sorry
theorem error_decay {ε : Rat} (he : 0 < ε) : ∃ N, ∀ n, N ≤ n → error n < ε := by sorry
theorem same_cut {v : Nat → Rat} {c : Rat → Prop} (op : ∀ y, c y → ∃ z, y < z ∧ c z) (h : ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → Within c (v n) ε) : Regular v ∧ cut v = c := by sorry
theorem open_limit (p : Params) (f : Kernel) (y : Rat) (hy : limitCut p f y) : ∃ z, y < z ∧ limitCut p f z := by sorry
theorem wider {c : Rat → Prop} {a e u : Rat} (h : Within c a e) (he : e ≤ u) : Within c a u := by sorry
theorem distribution {R : Nat → Nat} {s m : Nat} (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) {f : Nat → Rat} (hf : UnitTest f) : Regular (fun i => (law (R i) m).E f) ∧ cut (fun i => (law (R i) m).E f) = event s m f := by sorry
def ranks (s m i : Nat) := 2*i+2+(s+m)%2
theorem ranks_parity {s : Nat} (hs : s ≤ 1) (m i : Nat) : (ranks s m i+m)%2=s := by sorry
theorem ranks_diverge (s m : Nat) : MomentDom.Diverges (ranks s m) := by sorry
theorem odd_laws (d : Nat) {f : Nat → Rat} (hf : UnitTest f) : event 0 (2*d+1) f = event 1 (2*d+1) f := by sorry
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.Cover
open scoped Classical
noncomputable section
def indicator (E : Nat → Prop) (x : Nat) := if E x then (1:Nat) else 0
def test (E : Nat → Prop) (x : Nat) := (indicator E x:Rat)
theorem is_test (E : Nat → Prop) : UnitTest (test E) := by sorry
theorem external_tv {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat} (p : Projection z B) (h : OfType B n m) (D : Domain B) (hn : 2 ≤ n) (E : Nat → Prop) : Within (event ((n+m)%2) m (test E)) (((presentation D).outside p (fun H => (presentation D).outside p (fun K => indicator E (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)))):Rat) / (((Presentation.E (model D))^2 : Nat) : Rat)) (error n) := by sorry
theorem quotient_tv {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat} (p : Projection z B) (h : OfType B n m) (D : Domain B) (hn : 2 ≤ n) (E : Nat → Prop) : Within (event ((n+m)%2) m (test E)) (((points D).sum (fun s => (points D).sum (fun t => (spaces D s).card * (spaces D t).card * indicator E (defect D s t))) : Rat) / (((Presentation.E (model D))^2 : Nat) : Rat)) (error n) := by sorry
end
theorem full_probability {s : Nat} (hs : s ≤ 1) (m : Nat) : event s m (fun _ => 1) = fun y => y < 1 := by sorry
theorem probability_sum {s : Nat} (hs : s ≤ 1) (m : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    let μ := fun i => law (ranks s m i) m
    (∀ k, Regular (fun i => (μ i).prob k) ∧
      cut (fun i => (μ i).prob k) = event s m (point · k)) ∧
    Regular (fun i => TestLimit.part (μ i) i f) ∧
      cut (fun i => TestLimit.part (μ i) i f) = event s m f := by sorry
end Dicyclic.ActualTests
