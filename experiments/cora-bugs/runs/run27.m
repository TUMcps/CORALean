% run27: set operations in options that were translated to CORA.cpp in December 2026: support vectors, pairs of
% classes, norm zonotopes, random points, products with an empty interval.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here); rng(1);
% [-2, 2] cut with x <= -1.5: [-2, -1.5]
R('conPolyZono and_ halfspace', 'P = conPolyZono(0,1,1,1) & polytope(1,-1.5); interval(P); out = ''no error'';');
R('conPolyZono and_ independent', 'P = conPolyZono(0,[],[],1) & conPolyZono(1,[],[],1); out = sprintf(''dimension %d'', dim(P));');
R('conPolyZono and_ equality', 'I = interval(conPolyZono([0;0],eye(2),eye(2)) & polytope([],[],[1 0],0.5)); out = sprintf(''x1 in [%g, %g]'', infimum(I(1)), supremum(I(1)));');
R('conPolyZono linComb', 'linComb(conPolyZono([0;0],eye(2),eye(2)),[1;1]); out = ''no error'';');
% a1 = 2, a1 in [-1, 1]
R('conPolyZono representsa_', 'out = sprintf(''emptySet %d'', representsa(conPolyZono(0,1,1,1,2,1),''emptySet''));');
% the unit disk and the box [-1,1]^2 along (1,0): 2
R('ellipsoid plus inner', 'E = plus(ellipsoid(eye(2)),interval([-1;-1],[1;1]),''inner''); out = sprintf(''support %.4f'', supportFunc(E,[1;0]));');
R('ellipsoid supportFunc_', '[v,x] = supportFunc(ellipsoid([1 0;0 0],[1;2]),[0;1]); out = [''value '' num2str(v) '', point '' mat2str(x)];');
R('polytope supportFunc_', '[v,x] = supportFunc(polytope([1 0],1),[0;1]); out = [''value '' num2str(v) '', point '' mat2str(x)];');
R('fullspace supportFunc_', '[v,x] = supportFunc(fullspace(2),[1;0]); out = [''value '' num2str(v) '', point '' mat2str(x)];');
R('ellipsoid zonotope', 'zonotope(ellipsoid([4 1;1 2]),''outer:norm''); out = ''no error'';');
R('conZonotope supportFunc_ point', '[v,x] = supportFunc(conZonotope([0;0],[1;0],1,1),[0;1]); out = [''point '' mat2str(x)];');
R('conZonotope supportFunc_ empty', 'out = sprintf(''value %g'', supportFunc(conZonotope([0;0],[1;0],1,3),[0;1]));');
% the point (0.5, 0.5)
R('polytope and_ equalities', 'I = interval(polytope([],[],eye(2),[.5;.5]) & conZonotope([0;0],eye(2))); out = [mat2str(infimum(I)) '' to '' mat2str(supremum(I))];');
% x1 <= -3 and [-1, 1]^2: empty
R('polytope and_ halfspace beyond', 'I = interval(polytope([1 0],-3) & conZonotope([0;0],eye(2))); out = [mat2str(infimum(I)) '' to '' mat2str(supremum(I))];');
R('zonotope polytope tight', 'polytope(zonotope([0;0],eye(2)),''outer:tight''); out = ''no error'';');
R('zonotope polytope comb', '[P,comb] = polytope(zonotope([0;0;0],[1 2 0 0;0 0 1 0;0 0 0 1])); out = sprintf(''%d halfspaces, %d rows of comb'', length(P.b), size(comb,1));');
% the box [-3,3] x [-1,1]^2: points with every |x_i| below its bound are inside
R('zonotope randPoint_ boundary', 'rng(1); p = randPoint(zonotope([0;0;0],[1 2 0 0;0 0 1 0;0 0 0 1]),50,''boundary''); out = sprintf(''%d of 50 inside'', sum(all(abs(p) < [3;1;1]-1e-6,1)));');
R('contSet randPoint gaussian', 'rng(1); p = randPoint(ellipsoid(eye(2),[0;0]),20,''gaussian''); out = sprintf(''%d of 20 points'', size(p,2));');
R('interval cartProd_ empty', 'P = cartProd(interval(1,2),interval.empty(1)); out = sprintf(''dimension %d, empty %d'', dim(P), representsa(P,''emptySet''));');
R('interval mtimes polytope', 'interval([1 0;0 1],[2 0;0 1])*polytope([eye(2);-eye(2)],ones(4,1)); out = ''no error'';');
R('specification check', '[~,~,io] = check(specification(polytope([1 0],1),''safeSet''),[0 2 3;0 0 0]); out = [''indObj '' mat2str(io)];');
