% run29: the functions that need a semidefinite solver (SDPT3; SeDuMi and MOSEK are not installed):
% ellipsoid conversions, unions, intersections and sums, the gains and estimates of the observers of
% linearSysDT. The private gain functions are copied into a temporary folder, which makes them callable.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
src = fullfile(fileparts(which('linearSysDT')), 'private');
tmp = tempname; mkdir(tmp);
% copies under other names (MATLAB refuses a private method of the class by its name) that print the
% code of every solve of a semidefinite program
for f = dir(fullfile(src, 'priv_observe_*.m'))'
    s = strrep(fileread(fullfile(src, f.name)), 'priv_observe_', 'x_observe_');
    s = strrep(s, 'solpb = optimize(constraint, objective, options_sdp);', 'solpb = optimize(constraint, objective, options_sdp); fprintf(''SOLVE %d;'', solpb.problem);');
    fid = fopen(fullfile(tmp, strrep(f.name, 'priv_', 'x_')), 'w'); fwrite(fid, s); fclose(fid);
end
addpath(tmp);
global P0 %#ok<GVMIS>
P0 = 'P = polytope([-1 0;0 -1;1 1],[0;0;3]); ';
R('polytope ellipsoid inner', [P0 'E = ellipsoid(P,''inner''); c = E.q; out = sprintf(''center (%.4f,%.4f), in P: %d'', c, contains(P,c));']);
R('polytope ellipsoid inner V', 'E = ellipsoid(polytope([0 3 0;0 0 3]),''inner''); out = ''no error'';');
R('polytope ellipsoid inner flat', 'E = ellipsoid(polytope([1 0;-1 0;0 1;0 -1],[1;1;0;0]),''inner''); out = ''no error'';');
R('zonotope ellipsoid', 'E = ellipsoid(zonotope([0;0],[1 2;1 2])); out = ''no error'';');
R('ellipsoid zonotope norm_bnd', 'Z = zonotope(ellipsoid([4 1;1 2]),''outer:norm_bnd''); out = ''no error'';');
R('ellipsoid or point', 'E = or(ellipsoid(eye(2)),[3;0]); out = ''no error'';');
R('ellipsoid and inner disjoint', 'E = and(ellipsoid(eye(2),[1;0]),ellipsoid(eye(2),[9;0]),''inner''); out = sprintf(''empty %d'', representsa(E,''emptySet''));');
R('ellipsoid plus flat', 'v = [1;2;3]; w = [1;0;-1]; E = plus(ellipsoid(v*v''+w*w''),ellipsoid(4*v*v''+w*w''),''outer''); out = ''no error'';');

% observers of the vehicle model
global M %#ok<GVMIS>
M = ['load(''vehicleModel_dim2.mat''); sys = linearSysDT(vehicle.A,vehicle.B,vehicle.c,vehicle.C,0.01); ' ...
    'o.solver = ''sdpt3''; p.W = zonotope([0;0],diag([0.2 0.1])); p.V = zonotope(0,0.1); ' ...
    'e.W = ellipsoid(diag([0.04 0.01])); e.V = ellipsoid(0.01); '];
R('ESO-D radii', [M '[~,P] = x_observe_gain_ESO_D(sys,e,o); out = sprintf(''CORA (%.5f,%.5f), ellipsoid (%.5f,%.5f)'', diag(P^-0.5), sqrt(diag(inv(P))));']);
R('ESO-C gain', [M 'x_observe_gain_ESO_C(sys,e,o); out = ''no error'';']);
R('PRad-A gain', [M 'x_observe_gain_PRadA(sys,p,o); out = ''no error'';']);
% the codes of YALMIP: 0 solved, 1 infeasible, 2 unbounded, 4 numerical problems
count = 'c = regexp(s,''SOLVE (\d+)'',''tokens''); c = cellfun(@(x) str2double(x{1}),c); out = sprintf(''%d solves, codes %s, gain (%.3f,%.3f)'', numel(c), mat2str(unique(c)), L);';
R('PRad-B gain', [M 's = evalc(''L = x_observe_gain_PRadB(sys,p,o);''); ' count]);
R('PRad-C gain', [M 's = evalc(''L = x_observe_gain_PRadC(sys,p,o);''); ' count]);
R('PRad-D gain', [M 's = evalc(''L = x_observe_gain_PRadD(sys,p,o);''); ' count]);
R('PRad-E gain', [M 's = evalc(''L = x_observe_gain_PRadE(sys,p,o);''); ' count]);
R('Hinf-G gain', [M 'p.V = zonotope(0,[0.1 0.05]); x_observe_gain_HinfG(sys,p,o); out = ''no error'';']);
R('ROPO', [M 'x_observe_ROPO(sys,p,o); out = ''no error'';']);
