% run26: linear systems with a disturbance, a measurement noise and a feedthrough: verify by the support function
% against a set W or V that is a zonotope, and the outputs of reachInner.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
% x' = -x + u + E w, y = x + F v; R0 = +-0.01, U = +-0.1, t in [0, 1], safe: y <= b
p = 'params = struct(''tFinal'',1,''R0'',zonotope(0,0.01),''U'',zonotope(0,0.1)); options = struct(''verifyAlg'',''%s''); ';
s = 'res = verify(linearSys(-1,1,0,1,0,0,%g,%g), params, options, specification(polytope(1,%g),''safeSet'')); out = sprintf(''verified: %%d'', res);';
f = @(alg,set,E,F,b) [sprintf(p,alg) set sprintf(s,E,F,b)];
% F = 2, V = +-1: y reaches 2 at t = 0
R('verify noise zonotope', f('reachavoid:supportFunc', 'params.V = zonotope(0,1); ', 1, 2, 1.5));
R('verify noise zonotope, other algorithm', f('reachavoid:zonotope', 'params.V = zonotope(0,1); ', 1, 2, 1.5));
% E = 2, W = +-1: x reaches 0.01 e^-1 + (0.1 + 2)(1 - e^-1) = 1.33 at t = 1
R('verify disturbance zonotope', f('reachavoid:supportFunc', 'params.W = zonotope(0,1); ', 2, 1, 1));
R('verify disturbance interval', f('reachavoid:supportFunc', 'params.W = interval(-1,1); ', 2, 1, 1));
R('verify disturbance zonotope, other algorithm', f('reachavoid:zonotope', 'params.W = zonotope(0,1); ', 2, 1, 1));
% y = x + 2 u, x' = -x + 3 u + 1 from x = 0, u in 1 +- 0.1: at t = 1 y = 4 (1 - e^-1) + 2 = 4.53 for u = 1
R('reachInner feedthrough', 'sys = linearSys(-1,3,1,1,2); params = struct(''tFinal'',1,''R0'',zonotope(0),''U'',zonotope(1,0.1)); options = struct(''timeStep'',0.1,''zonotopeOrder'',50,''taylorTerms'',10); Y = reachInner(sys,params,options); I = interval(Y.timePoint.set{end}); out = sprintf(''y(1) in [%.3f, %.3f]'', infimum(I), supremum(I));');
% x' = -x + u + w, w = 5: x(1) = 5 (1 - e^-1) + ... = 3.16
R('reachInner disturbance', 'sys = linearSys(-1,1,0,1,0,0,1,1); params = struct(''tFinal'',1,''R0'',zonotope(0),''U'',zonotope(0,0.1),''W'',zonotope(5)); options = struct(''timeStep'',0.1,''zonotopeOrder'',50,''taylorTerms'',10); Y = reachInner(sys,params,options); I = interval(Y.timePoint.set{end}); out = sprintf(''x(1) in [%.3f, %.3f]'', infimum(I), supremum(I));');
