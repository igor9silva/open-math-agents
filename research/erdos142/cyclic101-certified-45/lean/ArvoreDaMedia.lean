import MediaDePolinomiosAfins
namespace Erdos142Polynomial
def Expr.firstChild : Expr → Expr
  | .plus l _ => l
  | e => e
def Expr.secondChild : Expr → Expr
  | .plus _ r => r
  | _ => .zero
end Erdos142Polynomial
