def total (items coupon : Nat) : Nat :=
  let shipping := if items ≥ 5000 then 0 else 500
  (items - coupon) + shipping

def totalIs (items coupon : Nat) (result : Int) : Bool :=
  result == total items coupon
