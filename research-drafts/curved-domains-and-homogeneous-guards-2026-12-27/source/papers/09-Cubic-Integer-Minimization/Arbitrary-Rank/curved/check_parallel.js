// Exact integer tests for parallel.md. Run with node check_parallel.js.
"use strict";
function checkParallel() {
    const assert = x => { if (!x) throw new Error("comparison failed"); };
    // Feasible set x >= 0, 0 <= y <= x. The explicit repair is within
    // 2d in sup norm and the original coordinates are bounded by R.
    const cost = (x,y) => 3*x*x*x - 7*x*y*y + 2*y*y - 9*x + 2;
    let repairs = 0, endpoints = 0, strips = 0;
    for (let x=-52; x<=52; ++x) for (let y=-52; y<=52; ++y) {
        const d = Math.max(0, -x, -y, y-x);
        const X = Math.max(0,x), Y = Math.max(0,Math.min(X,y));
        const rho = x*x+y*y;
        assert(0<=Y && Y<=X && Math.max(Math.abs(x-X),Math.abs(y-Y))<=2*d);
        for (const H of [rho+d, rho+d+1, rho+d+100]) {
            const lifted = cost(x,y)+256*H*(H-rho);
            if (d>0) {
                assert(lifted > cost(X,Y));
                ++repairs;
            } else {
                assert(lifted >= cost(X,Y) && (lifted===cost(X,Y))===(H===rho));
                ++endpoints;
            }
        }
        // D=x^2, rec(P) intersect ker(D) is the positive y axis on y>=x-2.
        if (y>=x-2) {
            const value = rho*x*x+y*y*y-3*x*y*y-11*rho;
            assert(Math.abs(y-Math.max(0,y)) <= Math.abs(x)+2);
            if (Math.abs(x)>=8) assert(value>0);
            ++strips;
        }
    }
    return {repairs, endpoints, strips};
}
console.log(checkParallel());
